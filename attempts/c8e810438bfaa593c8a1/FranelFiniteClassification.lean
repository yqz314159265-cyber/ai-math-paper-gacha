import FranelBoundary
import FranelCoprimeRows

namespace OeisA242174

private def rowsForOrder (r : ℕ) : List (ℕ × ℕ) :=
  if r = 3 then franelCoprimeRows3 else if r = 4 then franelCoprimeRows4 else franelCoprimeRows5

private theorem covered :
    ∀ e : Fin 3, ∀ i : Fin 16, 0 < i.val → ¬ (e.val = 2 ∧ i.val = 4) →
      i.val ∈ (rowsForOrder (e.val+3)).map Prod.fst := by decide +kernel

private theorem row_of_index {rows : List (ℕ × ℕ)} {n : ℕ} (h : n ∈ rows.map Prod.fst) :
    ∃ d, (n,d) ∈ rows := by
  obtain ⟨⟨x,d⟩, hd, heq⟩ := List.mem_map.mp h
  change x = n at heq
  exact ⟨d, heq ▸ hd⟩

/-- Exact finite version of the eventual-existence question on a 3-by-15 box. -/
theorem primitive_ne_one_small_box {r n : ℕ} (hrlo : 3 ≤ r) (hrhi : r ≤ 5)
    (hnlo : 1 ≤ n) (hnhi : n ≤ 15) :
    primitivePrimeDivisorFranel r n ≠ 1 ↔ ¬ (r = 5 ∧ n = 4) := by
  constructor
  · rintro hn ⟨rfl,rfl⟩
    exact hn no_new_prime_at_five_four
  · intro h
    let e : Fin 3 := ⟨r-3, by omega⟩
    let i : Fin 16 := ⟨n, by omega⟩
    have hex : ¬ (e.val = 2 ∧ i.val = 4) := by
      change ¬ (r-3 = 2 ∧ n = 4)
      omega
    have hm := covered e i hnlo hex
    change n ∈ (rowsForOrder (r-3+3)).map Prod.fst at hm
    rw [Nat.sub_add_cancel hrlo] at hm
    have hw := row_of_index hm
    interval_cases r
    · exact primitive_ne_one_of_franelCoprimeRows3 hnlo hw
    · exact primitive_ne_one_of_franelCoprimeRows4 hnlo hw
    · exact primitive_ne_one_of_franelCoprimeRows5 hnlo hw

end OeisA242174
