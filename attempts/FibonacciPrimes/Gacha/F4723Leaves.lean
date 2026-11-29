import Gacha.CertifiedPrefix

namespace MathGacha

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def f4723SmallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]
theorem f4723SmallPrimesPrime : ∀ q ∈ f4723SmallPrimes, Nat.Prime q := by
  intro q hq
  simp only [f4723SmallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

def f4723LeafPrefix00 : List LucasCertificate := []
theorem f4723LeafPrefix00_prime : ∀ c ∈ f4723LeafPrefix00, c.modulus.Prime := by simp [f4723LeafPrefix00]

def f4723LeafBatch00 : List LucasCertificate := [
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
]
theorem f4723LeafBatch00_check : lucasCertificatesCheckAux f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix00) f4723LeafBatch00 = true := by
  decide +kernel

theorem f4723LeafBatch00_prime : ∀ c ∈ f4723LeafBatch00, c.modulus.Prime := by
  exact lucasCertificatesCheckAux_sound f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix00) f4723LeafBatch00
    f4723SmallPrimesPrime (lucasCertificateTargets_sound _ f4723LeafPrefix00_prime) f4723LeafBatch00_check

def f4723LeafPrefix01 : List LucasCertificate := f4723LeafPrefix00 ++ f4723LeafBatch00
theorem f4723LeafPrefix01_prime : ∀ c ∈ f4723LeafPrefix01, c.modulus.Prime := by
  intro c hc
  simp only [f4723LeafPrefix01, List.mem_append] at hc
  rcases hc with hc | hc
  · exact f4723LeafPrefix00_prime c hc
  · exact f4723LeafBatch00_prime c hc

def f4723LeafBatch01 : List LucasCertificate := [
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨367, 6, [2, 3, 61]⟩,
  ⟨547, 2, [2, 3, 7, 13]⟩,
  ⟨787, 2, [2, 3, 131]⟩,
  ⟨877, 2, [2, 2, 3, 73]⟩,
]
theorem f4723LeafBatch01_check : lucasCertificatesCheckAux f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix01) f4723LeafBatch01 = true := by
  decide +kernel

theorem f4723LeafBatch01_prime : ∀ c ∈ f4723LeafBatch01, c.modulus.Prime := by
  exact lucasCertificatesCheckAux_sound f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix01) f4723LeafBatch01
    f4723SmallPrimesPrime (lucasCertificateTargets_sound _ f4723LeafPrefix01_prime) f4723LeafBatch01_check

def f4723LeafPrefix02 : List LucasCertificate := f4723LeafPrefix01 ++ f4723LeafBatch01
theorem f4723LeafPrefix02_prime : ∀ c ∈ f4723LeafPrefix02, c.modulus.Prime := by
  intro c hc
  simp only [f4723LeafPrefix02, List.mem_append] at hc
  rcases hc with hc | hc
  · exact f4723LeafPrefix01_prime c hc
  · exact f4723LeafBatch01_prime c hc

def f4723LeafBatch02 : List LucasCertificate := [
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨743, 5, [2, 7, 53]⟩,
  ⟨1487, 5, [2, 743]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
]
theorem f4723LeafBatch02_check : lucasCertificatesCheckAux f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix02) f4723LeafBatch02 = true := by
  decide +kernel

theorem f4723LeafBatch02_prime : ∀ c ∈ f4723LeafBatch02, c.modulus.Prime := by
  exact lucasCertificatesCheckAux_sound f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix02) f4723LeafBatch02
    f4723SmallPrimesPrime (lucasCertificateTargets_sound _ f4723LeafPrefix02_prime) f4723LeafBatch02_check

def f4723LeafPrefix03 : List LucasCertificate := f4723LeafPrefix02 ++ f4723LeafBatch02
theorem f4723LeafPrefix03_prime : ∀ c ∈ f4723LeafPrefix03, c.modulus.Prime := by
  intro c hc
  simp only [f4723LeafPrefix03, List.mem_append] at hc
  rcases hc with hc | hc
  · exact f4723LeafPrefix02_prime c hc
  · exact f4723LeafBatch02_prime c hc

def f4723LeafBatch03 : List LucasCertificate := [
  ⟨2707, 2, [2, 3, 11, 41]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨2719, 3, [2, 3, 3, 151]⟩,
  ⟨727, 5, [2, 3, 11, 11]⟩,
  ⟨2909, 2, [2, 2, 727]⟩,
]
theorem f4723LeafBatch03_check : lucasCertificatesCheckAux f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix03) f4723LeafBatch03 = true := by
  decide +kernel

theorem f4723LeafBatch03_prime : ∀ c ∈ f4723LeafBatch03, c.modulus.Prime := by
  exact lucasCertificatesCheckAux_sound f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix03) f4723LeafBatch03
    f4723SmallPrimesPrime (lucasCertificateTargets_sound _ f4723LeafPrefix03_prime) f4723LeafBatch03_check

def f4723LeafPrefix04 : List LucasCertificate := f4723LeafPrefix03 ++ f4723LeafBatch03
theorem f4723LeafPrefix04_prime : ∀ c ∈ f4723LeafPrefix04, c.modulus.Prime := by
  intro c hc
  simp only [f4723LeafPrefix04, List.mem_append] at hc
  rcases hc with hc | hc
  · exact f4723LeafPrefix03_prime c hc
  · exact f4723LeafBatch03_prime c hc

def f4723LeafBatch04 : List LucasCertificate := [
  ⟨5741, 2, [2, 2, 5, 7, 41]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨6691, 2, [2, 3, 5, 223]⟩,
  ⟨9491, 2, [2, 5, 13, 73]⟩,
]
theorem f4723LeafBatch04_check : lucasCertificatesCheckAux f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix04) f4723LeafBatch04 = true := by
  decide +kernel

theorem f4723LeafBatch04_prime : ∀ c ∈ f4723LeafBatch04, c.modulus.Prime := by
  exact lucasCertificatesCheckAux_sound f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix04) f4723LeafBatch04
    f4723SmallPrimesPrime (lucasCertificateTargets_sound _ f4723LeafPrefix04_prime) f4723LeafBatch04_check

def f4723LeafPrefix05 : List LucasCertificate := f4723LeafPrefix04 ++ f4723LeafBatch04
theorem f4723LeafPrefix05_prime : ∀ c ∈ f4723LeafPrefix05, c.modulus.Prime := by
  intro c hc
  simp only [f4723LeafPrefix05, List.mem_append] at hc
  rcases hc with hc | hc
  · exact f4723LeafPrefix04_prime c hc
  · exact f4723LeafBatch04_prime c hc

def f4723LeafBatch05 : List LucasCertificate := [
  ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨12821, 2, [2, 2, 5, 641]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨13463, 5, [2, 53, 127]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
]
theorem f4723LeafBatch05_check : lucasCertificatesCheckAux f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix05) f4723LeafBatch05 = true := by
  decide +kernel

theorem f4723LeafBatch05_prime : ∀ c ∈ f4723LeafBatch05, c.modulus.Prime := by
  exact lucasCertificatesCheckAux_sound f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix05) f4723LeafBatch05
    f4723SmallPrimesPrime (lucasCertificateTargets_sound _ f4723LeafPrefix05_prime) f4723LeafBatch05_check

def f4723LeafPrefix06 : List LucasCertificate := f4723LeafPrefix05 ++ f4723LeafBatch05
theorem f4723LeafPrefix06_prime : ∀ c ∈ f4723LeafPrefix06, c.modulus.Prime := by
  intro c hc
  simp only [f4723LeafPrefix06, List.mem_append] at hc
  rcases hc with hc | hc
  · exact f4723LeafPrefix05_prime c hc
  · exact f4723LeafBatch05_prime c hc

def f4723LeafBatch06 : List LucasCertificate := [
  ⟨14057, 3, [2, 2, 2, 7, 251]⟩,
  ⟨15761, 3, [2, 2, 2, 2, 5, 197]⟩,
  ⟨1009, 11, [2, 2, 2, 2, 3, 3, 7]⟩,
  ⟨10091, 2, [2, 5, 1009]⟩,
  ⟨383459, 2, [2, 19, 10091]⟩,
]
theorem f4723LeafBatch06_check : lucasCertificatesCheckAux f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix06) f4723LeafBatch06 = true := by
  decide +kernel

theorem f4723LeafBatch06_prime : ∀ c ∈ f4723LeafBatch06, c.modulus.Prime := by
  exact lucasCertificatesCheckAux_sound f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix06) f4723LeafBatch06
    f4723SmallPrimesPrime (lucasCertificateTargets_sound _ f4723LeafPrefix06_prime) f4723LeafBatch06_check

def f4723LeafPrefix07 : List LucasCertificate := f4723LeafPrefix06 ++ f4723LeafBatch06
theorem f4723LeafPrefix07_prime : ∀ c ∈ f4723LeafPrefix07, c.modulus.Prime := by
  intro c hc
  simp only [f4723LeafPrefix07, List.mem_append] at hc
  rcases hc with hc | hc
  · exact f4723LeafPrefix06_prime c hc
  · exact f4723LeafBatch06_prime c hc

def f4723LeafBatch07 : List LucasCertificate := [
  ⟨23, 5, [2, 11]⟩,
  ⟨1013, 3, [2, 2, 11, 23]⟩,
  ⟨2027, 2, [2, 1013]⟩,
  ⟨514859, 2, [2, 127, 2027]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
]
theorem f4723LeafBatch07_check : lucasCertificatesCheckAux f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix07) f4723LeafBatch07 = true := by
  decide +kernel

theorem f4723LeafBatch07_prime : ∀ c ∈ f4723LeafBatch07, c.modulus.Prime := by
  exact lucasCertificatesCheckAux_sound f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix07) f4723LeafBatch07
    f4723SmallPrimesPrime (lucasCertificateTargets_sound _ f4723LeafPrefix07_prime) f4723LeafBatch07_check

def f4723LeafPrefix08 : List LucasCertificate := f4723LeafPrefix07 ++ f4723LeafBatch07
theorem f4723LeafPrefix08_prime : ∀ c ∈ f4723LeafPrefix08, c.modulus.Prime := by
  intro c hc
  simp only [f4723LeafPrefix08, List.mem_append] at hc
  rcases hc with hc | hc
  · exact f4723LeafPrefix07_prime c hc
  · exact f4723LeafBatch07_prime c hc

def f4723LeafBatch08 : List LucasCertificate := [
  ⟨5431, 3, [2, 3, 5, 181]⟩,
  ⟨553963, 2, [2, 3, 17, 5431]⟩,
]
theorem f4723LeafBatch08_check : lucasCertificatesCheckAux f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix08) f4723LeafBatch08 = true := by
  decide +kernel

theorem f4723LeafBatch08_prime : ∀ c ∈ f4723LeafBatch08, c.modulus.Prime := by
  exact lucasCertificatesCheckAux_sound f4723SmallPrimes (lucasCertificateTargets f4723LeafPrefix08) f4723LeafBatch08
    f4723SmallPrimesPrime (lucasCertificateTargets_sound _ f4723LeafPrefix08_prime) f4723LeafBatch08_check

def f4723LeafPrefix09 : List LucasCertificate := f4723LeafPrefix08 ++ f4723LeafBatch08
theorem f4723LeafPrefix09_prime : ∀ c ∈ f4723LeafPrefix09, c.modulus.Prime := by
  intro c hc
  simp only [f4723LeafPrefix09, List.mem_append] at hc
  rcases hc with hc | hc
  · exact f4723LeafPrefix08_prime c hc
  · exact f4723LeafBatch08_prime c hc

def f4723LeafKnownFinal : List ℕ := f4723SmallPrimes ++ lucasCertificateTargets f4723LeafPrefix09
theorem f4723LeafKnownFinal_prime : ∀ q ∈ f4723LeafKnownFinal, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with hsmall | hcert
  · exact f4723SmallPrimesPrime q hsmall
  · exact lucasCertificateTargets_sound f4723LeafPrefix09 f4723LeafPrefix09_prime q hcert

def f4723Leaves : List ℕ := [2, 3, 5, 7, 11, 13, 19, 31, 61, 73, 131, 197, 257, 367, 547, 787, 877, 1049, 1487, 2707, 2719, 2909, 5741, 6691, 9491, 12821, 13463, 14057, 15761, 383459, 514859, 553963]
theorem f4723LeavesPrime : ∀ q ∈ f4723Leaves, Nat.Prime q := by
  have hmem : f4723Leaves.all (fun q => decide (q ∈ f4723LeafKnownFinal)) = true := by decide +kernel
  intro q hq
  have hqknown := List.all_eq_true.mp hmem q hq
  exact f4723LeafKnownFinal_prime q (of_decide_eq_true hqknown)

end MathGacha
