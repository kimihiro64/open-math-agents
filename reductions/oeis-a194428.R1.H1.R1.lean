import OMAReductions.R_oeis_a194428_R1
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.IntervalCases

namespace LagneauDescent
open Function

theorem direct_descent_mod9 (n : ℕ) (hn : 2 ≤ n) (h : n%9=2 ∨ n%9=4) :
    (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3)^[2] n < n := by
  have h0 : (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3)^[2] n = (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) ((fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) n) := by rfl
  rw [h0]
  rcases h with h | h
  · have hn3 : n%3=2 := by omega
    have hc : ((4*n+1)/3)%3=0 := by omega
    simp [hn3,hc]
    omega
  · have hn3 : n%3=1 := by omega
    have hc : ((4*n+2)/3)%3=0 := by omega
    simp [hn3,hc]
    omega

theorem branches_mod27 (n : ℕ) (hn : 2 ≤ n)
    (h : n%27=1 ∨ n%27=8 ∨ n%27=16 ∨ n%27=23) :
    (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3)^[3] n < n := by
  change (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) ((fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) ((fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) n)) < n
  let q := n/27
  have hq : n=27*q+n%27 := (Nat.div_add_mod n 27).symm
  rcases h with h | h | h | h
  · have hn' : n=27*q+1 := by omega
    have e1 : (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) (27*q+1)=36*q+2 := by
      have hr : (27*q+1)%3=1 := by omega
      simp [hr]; omega
    have e2 : (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) (36*q+2)=48*q+3 := by
      have hr : (36*q+2)%3=2 := by omega
      simp [hr]; omega
    have e3 : (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) (48*q+3)=16*q+1 := by
      have hr : (48*q+3)%3=0 := by omega
      simp [hr]; omega
    conv_lhs => rw [hn',e1,e2,e3]
    omega
  · have hn' : n=27*q+8 := by omega
    have e1 : (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) (27*q+8)=36*q+11 := by
      have hr : (27*q+8)%3=2 := by omega
      simp [hr]; omega
    have e2 : (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) (36*q+11)=48*q+15 := by
      have hr : (36*q+11)%3=2 := by omega
      simp [hr]; omega
    have e3 : (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) (48*q+15)=16*q+5 := by
      have hr : (48*q+15)%3=0 := by omega
      simp [hr]; omega
    conv_lhs => rw [hn',e1,e2,e3]
    omega
  · have hn' : n=27*q+16 := by omega
    have e1 : (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) (27*q+16)=36*q+22 := by
      have hr : (27*q+16)%3=1 := by omega
      simp [hr]; omega
    have e2 : (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) (36*q+22)=48*q+30 := by
      have hr : (36*q+22)%3=1 := by omega
      simp [hr]; omega
    have e3 : (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) (48*q+30)=16*q+10 := by
      have hr : (48*q+30)%3=0 := by omega
      simp [hr]; omega
    conv_lhs => rw [hn',e1,e2,e3]
    omega
  · have hn' : n=27*q+23 := by omega
    have e1 : (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) (27*q+23)=36*q+31 := by
      have hr : (27*q+23)%3=2 := by omega
      simp [hr]; omega
    have e2 : (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) (36*q+31)=48*q+42 := by
      have hr : (36*q+31)%3=1 := by omega
      simp [hr]; omega
    have e3 : (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) (48*q+42)=16*q+14 := by
      have hr : (48*q+42)%3=0 := by omega
      simp [hr]; omega
    conv_lhs => rw [hn',e1,e2,e3]
    omega

end LagneauDescent



namespace LagneauDescent
open Function OMA.S_oeis_a194428

theorem one_compressed (n : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ f^[k] n = (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) n := by
  by_cases h0 : n % 3 = 0
  · exact ⟨1,by decide,by decide,by simp [f,h0]⟩
  · refine ⟨2,by decide,by decide,?_⟩
    change f (f n) = (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3) n
    by_cases h1 : n%3=1
    · have h : (4*n+2)%3=0 := by omega
      simp [f,h1,h]
    · have h : (4*n+1)%3=0 := by omega
      simp [f,h0,h1,h]

theorem lift_compressed (n k : ℕ) : ∃ j : ℕ, k ≤ j ∧ j ≤ 2*k ∧ f^[j] n = (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3)^[k] n := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨j,h1,h2,hj⟩ := ih
    obtain ⟨t,ht1,ht2,ht⟩ := one_compressed ((fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3)^[k] n)
    refine ⟨t+j,by omega,by omega,?_⟩
    rw [iterate_add_apply, hj, ht, iterate_succ_apply']

theorem residue_descent (n : ℕ) (hn : 2 ≤ n)
    (h : n%3=0 ∨ n%9=2 ∨ n%9=4 ∨ n%27=1 ∨ n%27=8 ∨ n%27=16 ∨ n%27=23) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 6 ∧ f^[j] n < n := by
  have hsmall : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ (fun n : ℕ => if n%3=0 then n/3 else if n%3=1 then (4*n+2)/3 else (4*n+1)/3)^[k] n < n := by
    rcases h with h | h | h | h | h | h | h
    · refine ⟨1,by decide,by decide,?_⟩
      simp [h]
      omega
    · exact ⟨2,by decide,by decide,direct_descent_mod9 n hn (Or.inl h)⟩
    · exact ⟨2,by decide,by decide,direct_descent_mod9 n hn (Or.inr h)⟩
    · exact ⟨3,by decide,by decide,branches_mod27 n hn (Or.inl h)⟩
    · exact ⟨3,by decide,by decide,branches_mod27 n hn (Or.inr (Or.inl h))⟩
    · exact ⟨3,by decide,by decide,branches_mod27 n hn (Or.inr (Or.inr (Or.inl h)))⟩
    · exact ⟨3,by decide,by decide,branches_mod27 n hn (Or.inr (Or.inr (Or.inr h)))⟩
  obtain ⟨k,hk1,hk3,hkn⟩ := hsmall
  obtain ⟨j,hjk,hj2,e⟩ := lift_compressed n k
  exact ⟨j,by omega,by omega,e ▸ hkn⟩

end LagneauDescent

namespace OMA.R_oeis_a194428_R1_H1_R1

open OMA.S_oeis_a194428 Function

def H1 : Prop := ∀ n : ℕ, 9<n →
  (n%27=7 ∨ n%27=10 ∨ n%27=19 ∨ n%27=25) →
  ∃ k : ℕ, 1 ≤ k ∧ f^[k] n < n

def H2 : Prop := ∀ n : ℕ, 9<n →
  (n%27=5 ∨ n%27=14 ∨ n%27=17 ∨ n%27=26) →
  ∃ k : ℕ, 1 ≤ k ∧ f^[k] n < n

theorem main : H1 → H2 → OMA.R_oeis_a194428_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n%3=0 ∨ n%9=2 ∨ n%9=4 ∨ n%27=1 ∨ n%27=8 ∨ n%27=16 ∨ n%27=23
  · obtain ⟨j,hj,_,hdesc⟩ := LagneauDescent.residue_descent n (by omega) h
    exact ⟨j,hj,hdesc⟩
  · have hm : n%3=(n%27)%3 := by omega
    have hm' : n%9=(n%27)%9 := by omega
    rw [hm,hm'] at h
    have hr : n%27<27 := Nat.mod_lt _ (by decide)
    by_cases h3 : n%3=1
    · exact h1 n hn (by rw [hm] at h3; interval_cases e : n%27 <;> simp_all)
    · exact h2 n hn (by rw [hm] at h3; interval_cases e : n%27 <;> simp_all)

end OMA.R_oeis_a194428_R1_H1_R1
