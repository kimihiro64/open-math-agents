import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1_H2_R1

/-!
# Independent cuts and the degree profile of a hard core

An independent set cuts every incident edge. Applying this to all
neighborhoods and summing gives the second-moment test. The supporting
line through 9 and 10 uses the integrality of every degree.

Credit: @kimihiro64
-/

open SimpleGraph Finset
open scoped Classical

namespace CutVolume23

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/285134e84402ed3ea2352b5e090b51fe4c79065b/reductions/Erdos23.erdos_23.variants.n5.R2.H2.R3.H1.R2.H2.R2.lean#L996-L1007 (via LTS Wiki)
private lemma sum_nbhd_deg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, ∑ u ∈ G.neighborFinset v, G.degree u = ∑ u, G.degree u ^ 2 := by
  simp_rw [neighborFinset_eq_filter (G := G), Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
  congr 1
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  congr 1
  ext w
  simp [adj_comm]

private lemma cut_independent_volume (C : SimpleGraph (Fin 23))
    (I : Finset (Fin 23)) (hi : C.IsIndepSet (I : Set (Fin 23))) :
    ∃ c : Fin 23 → Bool,
      (∑ u, ∑ v, if C.Adj u v ∧ c u = c v then 1 else 0 : ℕ) +
        2 * (∑ v ∈ I, C.degree v) = ∑ v, C.degree v := by
  let c : Fin 23 → Bool := fun v => decide (v ∈ I)
  let a : Fin 23 → Fin 23 → ℕ := fun u v => if C.Adj u v then 1 else 0
  let b : Fin 23 → Fin 23 → ℕ := fun u v => if u ∈ I then a u v else 0
  have row (u : Fin 23) : (∑ v, a u v) = C.degree u := by
    simp only [a, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      ← C.neighborFinset_eq_filter, C.card_neighborFinset_eq_degree]
  have vol : (∑ u, ∑ v, b u v) = ∑ v ∈ I, C.degree v := by
    calc
      _ = ∑ u, if u ∈ I then C.degree u else 0 := by
        refine sum_congr rfl (fun u _ => ?_)
        by_cases h : u ∈ I <;> simp [b, h, row]
      _ = _ := by rw [← sum_filter]; simp
  have piece (u v : Fin 23) :
      (if C.Adj u v ∧ c u = c v then 1 else 0 : ℕ) + b u v + b v u = a u v := by
    by_cases h : C.Adj u v
    · have h' := h.symm
      by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
      · exact (hi hu hv h.ne h).elim
      all_goals simp [a, b, c, h, h', hu, hv]
    · have h' : ¬ C.Adj v u := fun hv => h hv.symm
      simp [a, b, h, h']
  refine ⟨c, ?_⟩
  have count : (∑ u, ∑ v, ((if C.Adj u v ∧ c u = c v then 1 else 0 : ℕ) +
      b u v + b v u)) = ∑ u, ∑ v, a u v :=
    sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => piece u v))
  have rev : (∑ u, ∑ v, b v u) = ∑ v ∈ I, C.degree v := by rw [sum_comm, vol]
  simp only [sum_add_distrib, vol, rev, row] at count
  omega

end CutVolume23

open CutVolume23

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro C ht
  by_cases h : ∃ c : Fin 23 → Bool,
      (∑ u, ∑ v, if C.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 38
  · exact Or.inl h
  right
  have even := C.sum_degrees_eq_twice_card_edges
  have light (I : Finset (Fin 23)) (hi : C.IsIndepSet (I : Set (Fin 23))) :
      2 * (∑ v ∈ I, C.degree v) + 40 ≤ ∑ v, C.degree v := by
    obtain ⟨c, hc⟩ := cut_independent_volume C I hi
    have nh : ¬ (∑ u, ∑ v, if C.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 38 :=
      fun hc' => h ⟨c, hc'⟩
    omega
  have localBound (v : Fin 23) :
      2 * (∑ w ∈ C.neighborFinset v, C.degree w) + 40 ≤ ∑ w, C.degree w := by
    apply light
    intro x hx y hy hxy hax
    exact C.isIndepSet_neighborSet_of_triangleFree ht v
      ((C.mem_neighborFinset v x).mp hx) ((C.mem_neighborFinset v y).mp hy) hxy hax
  have energy : 2 * (∑ v, C.degree v ^ 2) + 920 ≤ 23 * (∑ v, C.degree v) := by
    have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin 23))) (fun v _ => localBound v)
    simpa only [sum_add_distrib, ← Finset.mul_sum, sum_nbhd_deg, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul] using hsum
  have line (d : ℕ) : 19 * d ≤ d ^ 2 + 90 := by
    rw [sq]
    by_cases hd : d ≤ 9
    · have aux := Nat.mul_le_mul_right (10 - d) hd
      rw [Nat.mul_sub, Nat.mul_sub] at aux
      omega
    · have aux := Nat.mul_le_mul_left (d - 9) (show 10 ≤ d by omega)
      rw [Nat.sub_mul, Nat.sub_mul] at aux
      omega
  have bound : (∑ v, C.degree v) ≤ 214 := by
    have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin 23))) (fun v _ => line (C.degree v))
    rw [← Finset.mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum
    omega
  refine ⟨bound, ?_, energy, light⟩
  by_contra hn
  have lower (v : Fin 23) : 9 ≤ C.degree v :=
    Nat.le_of_not_gt (fun hv => hn ⟨v, by omega⟩)
  have reg (v : Fin 23) : C.degree v = 9 := by
    have hv := lower v
    have hl := localBound v
    have hw := Finset.sum_le_sum (s := C.neighborFinset v) (fun w _ => lower w)
    rw [sum_const, C.card_neighborFinset_eq_degree, smul_eq_mul] at hw
    omega
  have odd : (∑ v, C.degree v) = 207 := by
    simp [reg]
  omega
