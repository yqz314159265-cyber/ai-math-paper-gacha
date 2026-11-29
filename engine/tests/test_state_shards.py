import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest

ENGINE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ENGINE))
import coordinator
import state_shards

ROOT = ENGINE.parent


class PortfolioShardTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.state_path = Path(self.temp.name) / "state" / "PORTFOLIO.json"
        self.state_path.parent.mkdir()
        self.legacy_path = ROOT / "state" / "PORTFOLIO.json"
        self.full = coordinator.load_state(self.legacy_path)

    def tearDown(self):
        self.temp.cleanup()

    def _write(self, value):
        state_shards.write_portfolio(self.state_path, value, coordinator.atomic_json)

    def _disk(self):
        return json.loads(self.state_path.read_text(encoding="utf-8"))

    def _refs(self, disk):
        return state_shards._walk_refs(disk, self.state_path)

    def _manifest(self, disk):
        return state_shards.ShardStore(self.state_path).get(disk["_state_shards"]["ref"])

    def test_actual_legacy_portfolio_migration_is_lossless(self):
        loaded = coordinator.load_state(self.legacy_path)
        self.assertEqual(loaded, self.full)
        self._write(loaded)
        disk = self._disk()
        restored = state_shards.hydrate_portfolio(disk, self.state_path)
        self.assertEqual(restored, loaded)
        self.assertEqual(len(disk["scout_snapshot"]), min(state_shards.SCOUT_PREVIEW, len(loaded["scout_snapshot"])))
        receipt_count = sum("audit_receipt" in a for a in loaded["attempts"].values())
        self.assertEqual(sum("audit_receipt" in a for a in restored["attempts"].values()), receipt_count)

    def test_single_new_event_reuses_snapshot_and_old_history_blobs(self):
        self.full["events"] = [{"round": n, "event": "test"} for n in range(1, 2 * state_shards.CHUNK_SIZE + 1)]
        self._write(self.full)
        before = self._disk()
        refs_before = self._refs(before)
        changed = copy.deepcopy(self.full)
        changed["events"].append({"round": changed["round"] + 1, "event": "scratch event"})
        self._write(changed)
        after = self._disk()
        refs_after = self._refs(after)
        self.assertEqual(self._manifest(after)["scout_snapshot"]["ref"], self._manifest(before)["scout_snapshot"]["ref"])
        self.assertTrue(refs_before.issubset(refs_after))
        self.assertEqual(len(refs_after - refs_before), 1)
        self.assertEqual(state_shards.hydrate_portfolio(after, self.state_path), changed)

    def test_one_event_update_does_not_recompress_stable_catalog_or_receipts(self):
        self.full["events"] = [{"round": n, "event": "test"} for n in range(1, 2 * state_shards.CHUNK_SIZE + 1)]
        self._write(self.full)
        changed = copy.deepcopy(self.full)
        changed["events"].append({"round": changed["round"] + 1, "event": "one update"})
        original_gzip = state_shards._gzip
        calls = []

        def counting_gzip(raw):
            calls.append(len(raw))
            return original_gzip(raw)

        state_shards._gzip = counting_gzip
        try:
            state_shards.write_portfolio(self.state_path, changed, coordinator.atomic_json)
        finally:
            state_shards._gzip = original_gzip
        # The 1,950-row snapshot and six unchanged receipts are reused. Only
        # the rolling event chunk and compact reference index are compressed.
        self.assertEqual(len(calls), 2)
        self.assertTrue(all(size < 100_000 for size in calls))

    def test_one_receipt_revision_adds_one_immutable_blob(self):
        self._write(self.full)
        before = self._disk()
        refs_before = self._refs(before)
        changed = copy.deepcopy(self.full)
        target = next(a for a in changed["attempts"].values() if "audit_receipt" in a)
        target["audit_receipt"]["classification"] += "-revised"
        self._write(changed)
        after = self._disk()
        refs_after = self._refs(after)
        self.assertTrue(refs_before.issubset(refs_after))
        self.assertEqual(len(refs_after - refs_before), 1)
        self.assertEqual(state_shards.hydrate_portfolio(after, self.state_path), changed)

    def test_blobs_publish_before_main_and_failed_main_keeps_old_commit(self):
        self._write(self.full)
        old_bytes = self.state_path.read_bytes()
        changed = copy.deepcopy(self.full)
        changed["events"].append({"round": 999, "event": "new"})
        original_refs = self._refs(self._disk())

        def fail_main(path, disk_value):
            # Every referenced object exists and verifies before the main pointer moves.
            for ref in state_shards._walk_ref_objects(disk_value, path):
                state_shards.ShardStore(path).get(ref)
            raise OSError("simulated crash before main portfolio replacement")

        with self.assertRaisesRegex(OSError, "simulated crash"):
            state_shards.write_portfolio(self.state_path, changed, fail_main)
        self.assertEqual(self.state_path.read_bytes(), old_bytes)
        self.assertEqual(state_shards.hydrate_portfolio(self._disk(), self.state_path), self.full)
        self.assertTrue(original_refs.issubset(self._refs(self._disk())))

    def test_missing_or_corrupt_blob_rejects_resume(self):
        self._write(self.full)
        disk = self._disk()
        ref = self._manifest(disk)["scout_snapshot"]["ref"]
        path = self.state_path.parent / "history-shards" / (ref["sha256"] + ".json.gz")
        original = path.read_bytes()
        path.write_bytes(original[:-5] + b"BROKE")
        with self.assertRaises(ValueError):
            coordinator.load_state(self.state_path)
        path.unlink()
        with self.assertRaisesRegex(ValueError, "missing or unsafe"):
            coordinator.load_state(self.state_path)


if __name__ == "__main__":
    unittest.main(verbosity=2)
