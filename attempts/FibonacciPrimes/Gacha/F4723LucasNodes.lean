import Gacha.F4723Leaves
import Gacha.CertifiedPrefix

namespace MathGacha

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def f4723Known00 : List ℕ := f4723Leaves
theorem f4723Known00_prime : ∀ q ∈ f4723Known00, Nat.Prime q := f4723LeavesPrime

def f4723Batch00 : List LucasCertificate := [⟨2006657, 3, [2, 2, 2, 2, 2, 2, 2, 61, 257]⟩]
theorem f4723Batch00_check : lucasCertificatesCheck f4723Known00 f4723Batch00 = true := by
  decide +kernel

theorem f4723Batch00_prime : ∀ c ∈ f4723Batch00, Nat.Prime c.modulus :=
  lucasCertificatesCheck_sound _ _ f4723Known00_prime f4723Batch00_check

def f4723Known01 : List ℕ := f4723Known00 ++ lucasCertificateTargets f4723Batch00
theorem f4723Known01_prime : ∀ q ∈ f4723Known01, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact f4723Known00_prime q h
  · exact lucasCertificateTargets_sound _ f4723Batch00_prime q h

def f4723Batch01 : List LucasCertificate := [⟨25795969, 7, [2, 2, 2, 2, 2, 2, 2, 3, 11, 31, 197]⟩]
theorem f4723Batch01_check : lucasCertificatesCheck f4723Known01 f4723Batch01 = true := by
  decide +kernel

theorem f4723Batch01_prime : ∀ c ∈ f4723Batch01, Nat.Prime c.modulus :=
  lucasCertificatesCheck_sound _ _ f4723Known01_prime f4723Batch01_check

def f4723Known02 : List ℕ := f4723Known01 ++ lucasCertificateTargets f4723Batch01
theorem f4723Known02_prime : ∀ q ∈ f4723Known02, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact f4723Known01_prime q h
  · exact lucasCertificateTargets_sound _ f4723Batch01_prime q h

def f4723Batch02 : List LucasCertificate := [⟨2214453361, 11, [2, 2, 2, 2, 3, 5, 7, 197, 6691]⟩]
theorem f4723Batch02_check : lucasCertificatesCheck f4723Known02 f4723Batch02 = true := by
  decide +kernel

theorem f4723Batch02_prime : ∀ c ∈ f4723Batch02, Nat.Prime c.modulus :=
  lucasCertificatesCheck_sound _ _ f4723Known02_prime f4723Batch02_check

def f4723Known03 : List ℕ := f4723Known02 ++ lucasCertificateTargets f4723Batch02
theorem f4723Known03_prime : ∀ q ∈ f4723Known03, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact f4723Known02_prime q h
  · exact lucasCertificateTargets_sound _ f4723Batch02_prime q h

def f4723Batch03 : List LucasCertificate := [⟨227150265697, 5, [2, 2, 2, 2, 2, 3, 547, 1487, 2909]⟩]
theorem f4723Batch03_check : lucasCertificatesCheck f4723Known03 f4723Batch03 = true := by
  decide +kernel

theorem f4723Batch03_prime : ∀ c ∈ f4723Batch03, Nat.Prime c.modulus :=
  lucasCertificatesCheck_sound _ _ f4723Known03_prime f4723Batch03_check

def f4723Known04 : List ℕ := f4723Known03 ++ lucasCertificateTargets f4723Batch03
theorem f4723Known04_prime : ∀ q ∈ f4723Known04, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact f4723Known03_prime q h
  · exact lucasCertificateTargets_sound _ f4723Batch03_prime q h

def f4723Batch04 : List LucasCertificate := [⟨22627519, 6, [2, 3, 19, 73, 2719]⟩]
theorem f4723Batch04_check : lucasCertificatesCheck f4723Known04 f4723Batch04 = true := by
  decide +kernel

theorem f4723Batch04_prime : ∀ c ∈ f4723Batch04, Nat.Prime c.modulus :=
  lucasCertificatesCheck_sound _ _ f4723Known04_prime f4723Batch04_check

def f4723Known05 : List ℕ := f4723Known04 ++ lucasCertificateTargets f4723Batch04
theorem f4723Known05_prime : ∀ q ∈ f4723Known05, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact f4723Known04_prime q h
  · exact lucasCertificateTargets_sound _ f4723Batch04_prime q h

def f4723Batch05 : List LucasCertificate := [⟨414988698461, 2, [2, 2, 5, 7, 131, 22627519]⟩]
theorem f4723Batch05_check : lucasCertificatesCheck f4723Known05 f4723Batch05 = true := by
  decide +kernel

theorem f4723Batch05_prime : ∀ c ∈ f4723Batch05, Nat.Prime c.modulus :=
  lucasCertificatesCheck_sound _ _ f4723Known05_prime f4723Batch05_check

def f4723Known06 : List ℕ := f4723Known05 ++ lucasCertificateTargets f4723Batch05
theorem f4723Known06_prime : ∀ q ∈ f4723Known06, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact f4723Known05_prime q h
  · exact lucasCertificateTargets_sound _ f4723Batch05_prime q h

def f4723Batch06 : List LucasCertificate := [⟨5477332620091, 12, [2, 3, 5, 131, 2707, 514859]⟩]
theorem f4723Batch06_check : lucasCertificatesCheck f4723Known06 f4723Batch06 = true := by
  decide +kernel

theorem f4723Batch06_prime : ∀ c ∈ f4723Batch06, Nat.Prime c.modulus :=
  lucasCertificatesCheck_sound _ _ f4723Known06_prime f4723Batch06_check

def f4723Known07 : List ℕ := f4723Known06 ++ lucasCertificateTargets f4723Batch06
theorem f4723Known07_prime : ∀ q ∈ f4723Known07, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact f4723Known06_prime q h
  · exact lucasCertificateTargets_sound _ f4723Batch06_prime q h

def f4723Batch07 : List LucasCertificate := [⟨217835565631, 3, [2, 3, 5, 19, 31, 877, 14057]⟩]
theorem f4723Batch07_check : lucasCertificatesCheck f4723Known07 f4723Batch07 = true := by
  decide +kernel

theorem f4723Batch07_prime : ∀ c ∈ f4723Batch07, Nat.Prime c.modulus :=
  lucasCertificatesCheck_sound _ _ f4723Known07_prime f4723Batch07_check

def f4723Known08 : List ℕ := f4723Known07 ++ lucasCertificateTargets f4723Batch07
theorem f4723Known08_prime : ∀ q ∈ f4723Known08, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact f4723Known07_prime q h
  · exact lucasCertificateTargets_sound _ f4723Batch07_prime q h

def f4723Batch08 : List LucasCertificate := [⟨31498587119111339, 2, [2, 197, 367, 217835565631]⟩]
theorem f4723Batch08_check : lucasCertificatesCheck f4723Known08 f4723Batch08 = true := by
  decide +kernel

theorem f4723Batch08_prime : ∀ c ∈ f4723Batch08, Nat.Prime c.modulus :=
  lucasCertificatesCheck_sound _ _ f4723Known08_prime f4723Batch08_check

def f4723Known09 : List ℕ := f4723Known08 ++ lucasCertificateTargets f4723Batch08
theorem f4723Known09_prime : ∀ q ∈ f4723Known09, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact f4723Known08_prime q h
  · exact lucasCertificateTargets_sound _ f4723Batch08_prime q h

def f4723Batch09 : List LucasCertificate := [⟨32845130922638389, 2, [2, 2, 3, 131, 5741, 9491, 383459]⟩]
theorem f4723Batch09_check : lucasCertificatesCheck f4723Known09 f4723Batch09 = true := by
  decide +kernel

theorem f4723Batch09_prime : ∀ c ∈ f4723Batch09, Nat.Prime c.modulus :=
  lucasCertificatesCheck_sound _ _ f4723Known09_prime f4723Batch09_check

def f4723Known10 : List ℕ := f4723Known09 ++ lucasCertificateTargets f4723Batch09
theorem f4723Known10_prime : ∀ q ∈ f4723Known10, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact f4723Known09_prime q h
  · exact lucasCertificateTargets_sound _ f4723Batch09_prime q h

def f4723Batch10 : List LucasCertificate := [⟨1478910551, 51, [2, 5, 5, 13, 13, 13, 13463]⟩]
theorem f4723Batch10_check : lucasCertificatesCheck f4723Known10 f4723Batch10 = true := by
  decide +kernel

theorem f4723Batch10_prime : ∀ c ∈ f4723Batch10, Nat.Prime c.modulus :=
  lucasCertificatesCheck_sound _ _ f4723Known10_prime f4723Batch10_check

def f4723Known11 : List ℕ := f4723Known10 ++ lucasCertificateTargets f4723Batch10
theorem f4723Known11_prime : ∀ q ∈ f4723Known11, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact f4723Known10_prime q h
  · exact lucasCertificateTargets_sound _ f4723Batch10_prime q h

def f4723Batch11 : List LucasCertificate := [⟨2957821103, 5, [2, 1478910551]⟩]
theorem f4723Batch11_check : lucasCertificatesCheck f4723Known11 f4723Batch11 = true := by
  decide +kernel

theorem f4723Batch11_prime : ∀ c ∈ f4723Batch11, Nat.Prime c.modulus :=
  lucasCertificatesCheck_sound _ _ f4723Known11_prime f4723Batch11_check

def f4723Known12 : List ℕ := f4723Known11 ++ lucasCertificateTargets f4723Batch11
theorem f4723Known12_prime : ∀ q ∈ f4723Known12, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact f4723Known11_prime q h
  · exact lucasCertificateTargets_sound _ f4723Batch11_prime q h

def f4723Batch12 : List LucasCertificate := [⟨151688897446253, 2, [2, 2, 12821, 2957821103]⟩]
theorem f4723Batch12_check : lucasCertificatesCheck f4723Known12 f4723Batch12 = true := by
  decide +kernel

theorem f4723Batch12_prime : ∀ c ∈ f4723Batch12, Nat.Prime c.modulus :=
  lucasCertificatesCheck_sound _ _ f4723Known12_prime f4723Batch12_check

def f4723Known13 : List ℕ := f4723Known12 ++ lucasCertificateTargets f4723Batch12
theorem f4723Known13_prime : ∀ q ∈ f4723Known13, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact f4723Known12_prime q h
  · exact lucasCertificateTargets_sound _ f4723Batch12_prime q h

def f4723Batch13 : List LucasCertificate := [⟨303377794892507, 2, [2, 151688897446253]⟩]
theorem f4723Batch13_check : lucasCertificatesCheck f4723Known13 f4723Batch13 = true := by
  decide +kernel

theorem f4723Batch13_prime : ∀ c ∈ f4723Batch13, Nat.Prime c.modulus :=
  lucasCertificatesCheck_sound _ _ f4723Known13_prime f4723Batch13_check

def f4723Known14 : List ℕ := f4723Known13 ++ lucasCertificateTargets f4723Batch13
theorem f4723Known14_prime : ∀ q ∈ f4723Known14, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact f4723Known13_prime q h
  · exact lucasCertificateTargets_sound _ f4723Batch13_prime q h

def f4723Batch14 : List LucasCertificate := [⟨717185107125886549, 2, [2, 2, 3, 197, 303377794892507]⟩]
theorem f4723Batch14_check : lucasCertificatesCheck f4723Known14 f4723Batch14 = true := by
  decide +kernel

theorem f4723Batch14_prime : ∀ c ∈ f4723Batch14, Nat.Prime c.modulus :=
  lucasCertificatesCheck_sound _ _ f4723Known14_prime f4723Batch14_check

def f4723Known15 : List ℕ := f4723Known14 ++ lucasCertificateTargets f4723Batch14
theorem f4723Known15_prime : ∀ q ∈ f4723Known15, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact f4723Known14_prime q h
  · exact lucasCertificateTargets_sound _ f4723Batch14_prime q h

def f4723OrderFactors : List ℕ := [2, 2, 3, 5, 787, 1049, 15761, 553963, 2006657, 25795969, 2214453361, 227150265697, 414988698461, 5477332620091, 31498587119111339, 32845130922638389, 717185107125886549]
theorem f4723OrderFactorsPrime : ∀ q ∈ f4723OrderFactors, Nat.Prime q := by
  intro q hq
  simp only [f4723OrderFactors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact f4723LeavesPrime _ (by decide +kernel)
  · exact f4723LeavesPrime _ (by decide +kernel)
  · exact f4723LeavesPrime _ (by decide +kernel)
  · exact f4723LeavesPrime _ (by decide +kernel)
  · exact f4723LeavesPrime _ (by decide +kernel)
  · exact f4723LeavesPrime _ (by decide +kernel)
  · exact f4723LeavesPrime _ (by decide +kernel)
  · exact f4723LeavesPrime _ (by decide +kernel)
  · exact f4723Batch00_prime ⟨2006657, 3, [2, 2, 2, 2, 2, 2, 2, 61, 257]⟩ (by simp [f4723Batch00])
  · exact f4723Batch01_prime ⟨25795969, 7, [2, 2, 2, 2, 2, 2, 2, 3, 11, 31, 197]⟩ (by simp [f4723Batch01])
  · exact f4723Batch02_prime ⟨2214453361, 11, [2, 2, 2, 2, 3, 5, 7, 197, 6691]⟩ (by simp [f4723Batch02])
  · exact f4723Batch03_prime ⟨227150265697, 5, [2, 2, 2, 2, 2, 3, 547, 1487, 2909]⟩ (by simp [f4723Batch03])
  · exact f4723Batch05_prime ⟨414988698461, 2, [2, 2, 5, 7, 131, 22627519]⟩ (by simp [f4723Batch05])
  · exact f4723Batch06_prime ⟨5477332620091, 12, [2, 3, 5, 131, 2707, 514859]⟩ (by simp [f4723Batch06])
  · exact f4723Batch08_prime ⟨31498587119111339, 2, [2, 197, 367, 217835565631]⟩ (by simp [f4723Batch08])
  · exact f4723Batch09_prime ⟨32845130922638389, 2, [2, 2, 3, 131, 5741, 9491, 383459]⟩ (by simp [f4723Batch09])
  · exact f4723Batch14_prime ⟨717185107125886549, 2, [2, 2, 3, 197, 303377794892507]⟩ (by simp [f4723Batch14])

end MathGacha
