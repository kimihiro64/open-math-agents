import OMAReductions.R_oeis_a330433_R1

-- Reduction of the balanced Goldbach tail in oeis-a330433.R1.H2.
-- Credit: @kimihiro64

namespace OMA.R_oeis_a330433_R1_H2_R1

private def smallerPrimes : Array ℕ := #[499, 463, 503, 499, 487, 503, 491, 439, 509, 499, 499, 503, 503, 487, 509, 509, 487, 479, 491, 499, 521, 521, 523, 491, 509, 439, 491, 509, 487, 503, 521, 523, 509, 521, 523, 509, 503, 499, 521, 523, 541, 521, 523, 541, 521, 523, 547, 509, 541, 523, 509, 547, 499, 521, 547, 541, 557, 547, 547, 557, 523, 547, 563, 557, 523, 563, 563, 523, 569, 569, 571, 557, 569, 571, 563, 521, 577, 569, 571, 547, 569, 577, 547, 569, 577, 571, 587, 577, 577, 587, 569, 577, 593, 587, 577, 593, 593, 577, 599, 599, 601, 587, 599, 601, 593, 599, 607, 599, 601, 607, 569, 607, 613, 587, 613, 613, 617, 617, 619, 599, 601, 613, 599, 617, 619, 599, 613, 613, 617, 619, 631, 617, 619, 607, 617, 631, 631, 617, 631, 619, 641, 641, 643, 641, 643, 631, 647, 643, 607, 647, 643, 643, 653, 647, 619, 653, 653, 643, 659, 659, 661, 647, 653, 619, 653, 659, 661, 659, 661, 631, 659, 661, 673, 647, 673, 661, 677, 673, 631, 677, 661, 673, 683, 677, 661, 653, 683, 643, 677, 661, 691, 683, 677, 661, 647, 691, 661, 677, 659, 691, 701, 677, 673, 647, 701, 673, 653, 683, 709, 701, 683, 691, 683, 709, 691, 659, 701, 709, 719, 701, 709, 701, 719, 709, 677, 719, 727, 683, 719, 727, 719, 691, 733, 659, 727, 733, 701, 733, 739, 719, 739, 733, 743, 727, 739, 719, 743, 739, 701, 743, 751, 743, 733, 751, 701, 751]

private def row (i : ℕ) : Prop :=
  let n := 1002 + 2 * i
  let p := smallerPrimes[i]!
  p.Prime ∧ (n - p).Prime ∧ 2 * p ≤ n ∧ n < 3 * p

private instance (i : ℕ) : Decidable (row i) := by
  unfold row
  infer_instance

private def block (b : ℕ) : Prop := ∀ j : Fin 16, row (16*b+j)

private instance (b : ℕ) : Decidable (block b) := by
  unfold block
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem blocks (b : Fin 16) : block b := by
  fin_cases b <;> decide

private theorem checked_range (n : ℕ) (hlo : 1000 < n) (hhi : n ≤ 1512)
    (he : Even n) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n ∧ p≤q ∧ n<3*p := by
  obtain ⟨a, ha⟩ := he
  let i := a - 501
  have hn : n = 1002 + 2*i := by omega
  have hi : i < 256 := by omega
  have hb := blocks ⟨i / 16, by omega⟩ ⟨i % 16, Nat.mod_lt _ (by decide)⟩
  have heq : 16 * (i / 16) + i % 16 = i := by omega
  change row (16 * (i / 16) + i % 16) at hb
  rw [heq] at hb
  change (smallerPrimes[i]!).Prime ∧ ((1002+2*i) - smallerPrimes[i]!).Prime ∧
    2 * smallerPrimes[i]! ≤ 1002+2*i ∧ 1002+2*i < 3 * smallerPrimes[i]! at hb
  rw [← hn] at hb
  obtain ⟨hp, hq, h2, h3⟩ := hb
  exact ⟨smallerPrimes[i]!, n - smallerPrimes[i]!, hp, hq, by omega, by omega, h3⟩

def H1 : Prop :=
  ∀ n : ℕ, 1512 < n → Even n → 3 ∣ n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n ∧ p≤q ∧ n<4*p

def H2 : Prop :=
  ∀ n : ℕ, 1512 < n → Even n → ¬ 3 ∣ n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n ∧ p≤q ∧ n<4*p

theorem main : H1 → H2 → OMA.R_oeis_a330433_R1.H2 := by
  intro h1 h2 n hlo he
  by_cases hhi : n ≤ 1512
  · obtain ⟨p,q,hp,hq,hs,hle,h3⟩ := checked_range n hlo hhi he
    exact ⟨p,q,hp,hq,hs,hle,by omega⟩
  · by_cases hd : 3 ∣ n
    · exact h1 n (by omega) he hd
    · exact h2 n (by omega) he hd

end OMA.R_oeis_a330433_R1_H2_R1

