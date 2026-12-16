import FormalConjectures.Wikipedia.PerfectNumbers
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Zify

-- Credit: @kimihiro64
-- Robin1984, Odd perfect numbers, radical bound and equation (94).
-- Split an odd exponent 2a+1 into a and a+1. The smaller factor m
-- is an odd square. Its deficiency g divides m and fixes the missing
-- prime power. The last step only concerns squares passing the bound.

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R3

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/- The size bound uses the geometric sum comparison of Pascal Wallisch,
arXiv 2612.17714, Lemma 2.1 and Theorem 3.1. -/
namespace WallischGap

set_option maxHeartbeats 3200000 in
theorem divisorGap {n : ℕ} (hn : 0 < n) :
    σ 1 n * 2^σ 0 n ≤ 2*n*(2^σ 0 n - 1) ∨
    ∃ x y : ℕ, x.Coprime y ∧ n=x*y ∧ 2*x ≤ σ 1 x ∧ σ 1 x < 2^σ 0 n := by
  let G (x e : ℕ) : ℕ := ∑ j ∈ Finset.range (e+1), x^j
  let J (x e : ℕ) : ℝ := ∑ j ∈ Finset.range (e+1), (j:ℝ)*(x:ℝ)^j
  let L (x : ℕ) : ℝ := Real.log (x:ℝ)
  let C (x e : ℕ) : ℝ := e * (G x e : ℝ) / J x e - 1

  have Gpos (x e : ℕ) : 0 < G x e := by
    unfold G
    apply Finset.sum_pos'
    · intros; omega
    · exact ⟨0,Finset.mem_range.mpr (by omega),by simp⟩

  have Jpos {x e : ℕ} (hx : 0 < x) (he : 0 < e) : 0 < J x e := by
    apply Finset.sum_pos'
    · intro i _
      positivity
    · exact ⟨1,Finset.mem_range.mpr (by omega),by positivity⟩

  have Gcast (x e : ℕ) :
      (G x e : ℝ) = ∑ j ∈ Finset.range (e+1), (x:ℝ)^j := by
    simp [G,Nat.cast_sum]

  have Cnonneg {x e : ℕ} (hx : 0 < x) (he : 0 < e) : 0 ≤ C x e := by
    unfold C
    rw [sub_nonneg,le_div_iff₀ (Jpos hx he),one_mul,Gcast,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

  have Lmul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : L (x*y) = L x + L y := by
    unfold L
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]

  have Lpow (x e : ℕ) : L (x^e) = e*L x := by
    unfold L
    rw [Nat.cast_pow,Real.log_pow]

  have Lmono {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : L x ≤ L y :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)

  have Lequiv {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
      L x ≤ L y ↔ x ≤ y := by
    unfold L
    rw [Real.log_le_log_iff (by positivity) (by positivity)]
    norm_cast

  have tangent {x z e : ℕ} (hx : 0 < x) (hz : 0 < z) (he : 0 < e) :
      (L (G x e) - e*L x) - (L (G z e) - e*L z) ≤ C x e * (L (G z e) - L (G x e)) := by
    have hX : (0:ℝ) < G x e := by exact_mod_cast Gpos x e
    have hZ : (0:ℝ) < G z e := by exact_mod_cast Gpos z e
    have ht (j : ℕ) : ((j:ℝ)*(x:ℝ)^j)*(L z-L x) + (x:ℝ)^j*(L (G x e)-L (G z e)) ≤
        (z:ℝ)^j*((G x e:ℝ)/G z e) - (x:ℝ)^j := by
      have h := Real.log_le_sub_one_of_pos (by positivity :
        (0:ℝ) < ((z:ℝ)^j * (G x e:ℝ)) / ((x:ℝ)^j * (G z e:ℝ)))
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
      apply le_trans _ ((mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (x:ℝ)^j)).trans
        (le_of_eq (show _ = (z:ℝ)^j*((G x e:ℝ)/G z e) - (x:ℝ)^j by field_simp)))
      unfold L
      exact le_of_eq (by ring)
    have hs := Finset.sum_le_sum (s := Finset.range (e+1)) (fun j _ => ht j)
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,Finset.sum_sub_distrib,
        ← Finset.sum_mul,← Gcast,← Gcast] at hs
    have h0 : (G z e:ℝ)*((G x e:ℝ)/G z e) = G x e := by field_simp
    rw [h0, sub_self] at hs
    change J x e * (L z-L x) + (G x e:ℝ)*(L (G x e)-L (G z e)) ≤ 0 at hs
    have hj := Jpos hx he
    unfold C
    apply (mul_le_mul_iff_right₀ hj).mp
    rw [← mul_assoc, mul_sub (J x e) _ 1,mul_div_cancel₀ _ hj.ne']
    linarith only [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ e) hs]


  let H (e : ℕ → ℕ) (s : Finset ℕ) := ∏ p ∈ s, G p (e p)
  let N (e : ℕ → ℕ) (s : Finset ℕ) := ∏ p ∈ s, p^(e p)
  let D (e : ℕ → ℕ) (s : Finset ℕ) := ∏ p ∈ s, (e p + 1)
  let R (z : ℕ) := L (z-1) - L z

  have Hpos (e : ℕ → ℕ) (s : Finset ℕ) : 0 < H e s :=
    Finset.prod_pos fun _ _ => Gpos _ _
  have Npos {e : ℕ → ℕ} {s : Finset ℕ} (h : ∀ p ∈ s, 0 < p ∧ 0 < e p) :
      0 < N e s := Finset.prod_pos fun p hp => pow_pos (h p hp).1 _
  have Dpos (e : ℕ → ℕ) (s : Finset ℕ) : 0 < D e s :=
    Finset.prod_pos fun _ _ => Nat.succ_pos _

  have rowIdentity {z : ℕ} (hz : 1 < z) (a : ℕ) :
      L (z^(a+1)-1) = L (z-1) + L (G z a) := by
    have h := geom_sum_mul_add (z-1) (a+1)
    rw [Nat.sub_add_cancel hz.le] at h
    change G z a * (z-1) + 1 = z^(a+1) at h
    rw [← h, Nat.add_sub_cancel, mul_comm, Lmul (by omega) (Gpos _ _)]

  have rowRatio {z : ℕ} (hz : 1 < z) (a : ℕ) :
      L (G z a) - a*L z = R (z^(a+1)) - R z := by
    unfold R
    rw [rowIdentity hz,Lpow,Nat.cast_add,Nat.cast_one]
    ring

  have productCompare (e : ℕ → ℕ) (s : Finset ℕ)
      (hh : ∀ p ∈ s, 0 < p ∧ 0 < e p)
      (z A : ℕ) (hz : 1 < z) (hA : 0 < A) (t : ℝ) (ht : 0 ≤ t)
      (htc : ∀ p ∈ s, C p (e p) ≤ t)
      (hb : ∀ u ⊆ s, z^(D e u)-1 ≤ A * H e u) :
      L (H e s) - L (N e s) ≤ R (z^(D e s)) - R z + t*(L A - L (z-1)) := by
    induction s using Finset.strongInductionOn generalizing z A t with
    | _ s ih =>
      have h0 := hb ∅ (Finset.empty_subset _)
      simp only [D,H,Finset.prod_empty,pow_one,mul_one] at h0
      have hL : 0 ≤ L A - L (z-1) := sub_nonneg.mpr (Lmono (by omega) h0)
      by_cases ne : s.Nonempty
      · obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image s (fun p => C p (e p)) ne
        let v := s.erase p
        have hv : v ⊂ s := Finset.erase_ssubset hp
        have hsv : ∀ q ∈ v, 0 < q ∧ 0 < e q := fun q hq => hh q (hv.1 hq)
        have hxp := (hh p hp).1
        have hep := (hh p hp).2
        have hcz := Cnonneg hxp hep
        have hz' : 1 < z^(e p+1) := one_lt_pow₀ hz (Nat.succ_ne_zero _)
        have hh' (u : Finset ℕ) (hu : u ⊆ v) :
            (z^(e p+1))^(D e u)-1 ≤ (A*G p (e p)) * H e u := by
          have hpu : p ∉ u := fun h => (Finset.mem_erase.mp (hu h)).1 rfl
          have hsub : insert p u ⊆ s := Finset.insert_subset hp (hu.trans hv.1)
          have ht' := hb _ hsub
          unfold D H at ht'
          rw [Finset.prod_insert hpu,Finset.prod_insert hpu,pow_mul,← mul_assoc] at ht'
          exact ht'
        have htail := ih v hv hsv _ _ hz' (Nat.mul_pos hA (Gpos p (e p))) _
          hcz (fun q hq => hmax q (hv.1 hq)) hh'
        have heqH : H e s = G p (e p)*H e v :=
          (Finset.mul_prod_erase s (fun p => G p (e p)) hp).symm
        have heqN : N e s = p^(e p)*N e v :=
          (Finset.mul_prod_erase s (fun p => p^(e p)) hp).symm
        have heqD : D e s = (e p+1)*D e v :=
          (Finset.mul_prod_erase s (fun p => (e p+1)) hp).symm
        rw [heqH,heqN,heqD,pow_mul,Lmul (Gpos _ _) (Hpos _ _),
          Lmul (pow_pos hxp _) (Npos hsv), Lpow]
        rw [Lmul hA (Gpos _ _),rowIdentity hz] at htail
        have hr := tangent hxp (by omega : 0 < z) hep
        rw [rowRatio hz] at hr
        linarith only [hr,htail,mul_le_mul_of_nonneg_right (htc p hp) hL]
      · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
        simpa [H,N,D] using mul_nonneg ht hL


  have threshold {e : ℕ → ℕ} {s : Finset ℕ} (hh : ∀ p ∈ s, 0 < p ∧ 0 < e p)
      {A B : ℕ} (ha : 0 < A) (hab : A < B)
      (hb : ∀ u ⊆ s, (A+1)^(D e u)-1 ≤ A * H e u) :
      A * H e s * (A+1)^D e s ≤ B * N e s * ((A+1)^D e s-1) := by
    have ht : ∃ t : ℝ, 0 ≤ t ∧ ∀ p ∈ s, C p (e p) ≤ t := by
      by_cases h : s.Nonempty
      · obtain ⟨p,hp,hm⟩ := Finset.exists_max_image s (fun p => C p (e p)) h
        exact ⟨_,Cnonneg (hh p hp).1 (hh p hp).2,hm⟩
      · exact ⟨0,le_rfl,fun p hp => (h ⟨p,hp⟩).elim⟩
    obtain ⟨t,ht,hc⟩ := ht
    have hl := productCompare e s hh _ _ (by omega : 1 < A+1) ha t ht hc hb
    have hd : 1 < (A+1)^D e s := one_lt_pow₀ (by omega) (Dpos _ _).ne'
    have hs := Hpos e s
    have hn := Npos hh
    have hdp : 0 < (A+1)^D e s-1 := by omega
    have hA : 0 < (A+1) := by omega
    have hp := pow_pos hA (D e s)
    have hbpos : 0 < B := by omega
    apply (Lequiv (Nat.mul_pos (Nat.mul_pos ha hs) hp) (Nat.mul_pos (Nat.mul_pos hbpos hn) hdp)).mp
    rw [Lmul (Nat.mul_pos ha hs) hp,Lmul ha hs,
      Lmul (Nat.mul_pos (by omega : 0 < B) hn) hdp,Lmul (by omega : 0 < B) hn]
    unfold R at hl
    rw [Nat.add_sub_cancel] at hl
    linarith only [hl,Lmono hA hab]

  have gapMono {x y u v : ℕ} (hu : 0 < u) (hv : u ≤ v)
      (h : x*u ≤ y*(u-1)) : x*v ≤ y*(v-1) := by
    have hle := Nat.le_of_mul_le_mul_right
      (h.trans (Nat.mul_le_mul_left y (Nat.sub_le u 1))) hu
    have hh := Nat.mul_le_mul_right (v-u) hle
    rw [Nat.mul_sub,Nat.mul_sub] at hh
    have hx := Nat.mul_le_mul_left x hv
    have hy := Nat.mul_le_mul_left y hv
    have h1 := Nat.mul_le_mul_left y (show 1 ≤ u by omega)
    have h2 := Nat.mul_le_mul_left y (show 1 ≤ v by omega)
    rw [mul_one] at h1 h2
    rw [Nat.mul_sub,mul_one] at h ⊢
    omega

  have separate (e : ℕ → ℕ) (s : Finset ℕ)
      (hh : ∀ p ∈ s, 0 < p ∧ 0 < e p)
      (A B : ℕ) (ha : 0 < A) (hab : A < B) :
      A * H e s * (A+1)^D e s ≤ B * N e s * ((A+1)^D e s-1) ∨
      ∃ u ⊆ s, B * N e u ≤ A * H e u ∧ A * H e u < (A+1)^D e s := by
    induction s using Finset.strongInductionOn generalizing A B with
    | _ s ih =>
      by_cases hb : ∀ u ⊆ s, (A+1)^(D e u)-1 ≤ A * H e u
      · exact .inl (threshold hh ha hab hb)
      push Not at hb
      obtain ⟨u,hu,hu'⟩ := hb
      have hun : u.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h] at hu'
        simp [H,D] at hu'
      let v := s \ u
      have hv : v ⊂ s := Finset.sdiff_ssubset hu hun
      have hh' : ∀ p ∈ v, 0 < p ∧ 0 < e p := fun p hp => hh p (hv.1 hp)
      have hD : D e s = D e u * D e v := by
        rw [mul_comm]
        exact (Finset.prod_sdiff hu).symm
      have hZ : A*H e u+1 ≤ (A+1)^D e u := by omega
      by_cases hub : B*N e u ≤ A*H e u
      · right
        refine ⟨u,hu,hub,?_⟩
        have hle : D e u ≤ D e s := by rw [hD]; exact Nat.le_mul_of_pos_right _ (Dpos _ _)
        exact (show A * H e u < (A+1)^D e u by omega).trans_le
          (Nat.pow_le_pow_right (by omega) hle)
      have hp := Nat.mul_pos ha (Hpos e u)
      have hcmp : (A*H e u+1)^D e v ≤ (A+1)^D e s := by
        rw [hD, pow_mul]
        exact Nat.pow_le_pow_left hZ _
      rcases ih v hv hh' _ _ hp (lt_of_not_ge hub) with h|⟨w,hw,hlo,hhi⟩
      · left
        have hH : A*H e u*H e v = A*H e s := by
          rw [mul_assoc,mul_comm (H e u)]
          exact congrArg (A*·) (Finset.prod_sdiff hu)
        have hN : B*N e u*N e v = B*N e s := by
          rw [mul_assoc,mul_comm (N e u)]
          exact congrArg (B*·) (Finset.prod_sdiff hu)
        rw [hH,hN] at h
        exact gapMono (by positivity) hcmp h
      · right
        have hdis : Disjoint u w := by
          rw [Finset.disjoint_left]
          exact fun x hxu hxw => (Finset.mem_sdiff.mp (hw hxw)).2 hxu
        refine ⟨u ∪ w, Finset.union_subset hu (hw.trans hv.1),?_⟩
        have hH : A*H e (u ∪ w) = A*H e u*H e w := by
          unfold H
          rw [Finset.prod_union hdis, ← mul_assoc]
        have hN : B*N e (u ∪ w) = B*N e u*N e w := by
          unfold N
          rw [Finset.prod_union hdis, ← mul_assoc]
        rw [hH,hN]
        exact ⟨hlo,hhi.trans_le hcmp⟩


  have selectedCoprime {e : ℕ → ℕ} {s t : Finset ℕ}
      (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p) (hd : Disjoint s t) :
      (N e s).Coprime (N e t) := by
    unfold N
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    rw [Nat.coprime_prod_right_iff]
    intro q hq
    exact ((Nat.coprime_primes (hs _ hp) (ht _ hq)).mpr (fun h =>
      Finset.disjoint_left.mp hd hp (h.symm ▸ hq))).pow _ _

  have Hsigma {s : Finset ℕ} (e : ℕ → ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
      H e s = σ 1 (N e s) := by
    induction s using Finset.induction_on with
    | empty => simp [H,N]
    | @insert p s hps ih =>
      have hp := hs p (Finset.mem_insert_self _ _)
      have hh : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hc : (p^(e p)).Coprime (N e s) := by
        unfold N
        rw [Nat.coprime_prod_right_iff]
        intro q hq
        exact ((Nat.coprime_primes hp (hh q hq)).mpr (fun h => hps (h.symm ▸ hq))).pow _ _
      unfold N at hc
      unfold H N
      rw [Finset.prod_insert hps,Finset.prod_insert hps,
        isMultiplicative_sigma.map_mul_of_coprime hc,sigma_one_apply_prime_pow hp]
      exact congrArg (G p (e p) * ·) (ih hh)

  have hprime : ∀ p ∈ n.primeFactors, Nat.Prime p :=
    fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hh : ∀ p ∈ n.primeFactors, 0 < p ∧ 0 < n.factorization p := by
    intro p hp
    obtain ⟨hpr,hd,hne⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨hpr.pos, (hpr.pow_dvd_iff_le_factorization hne (k:=1)).mp (by simpa using hd)⟩
  have hN : N n.factorization n.primeFactors = n := by
    have hx := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hx
    exact hx
  have hD : D n.factorization n.primeFactors = σ 0 n := by
    rw [sigma_zero_apply,Nat.card_divisors hn.ne']
  have h := separate n.factorization n.primeFactors hh 1 2 (by decide) (by decide)
  rw [Hsigma _ hprime,hN,hD,one_mul] at h
  rcases h with h|⟨s,hs,hle,hlt⟩
  · exact .inl h
  · right
    let t := n.primeFactors \ s
    have hps : ∀ p ∈ s, Nat.Prime p := fun p hp => hprime p (hs hp)
    have hpt : ∀ p ∈ t, Nat.Prime p := fun p hp => hprime p (Finset.mem_sdiff.mp hp).1
    have hdis : Disjoint s t := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    rw [one_mul,Hsigma _ hps] at hle hlt
    refine ⟨N n.factorization s,N n.factorization t,selectedCoprime hps hpt hdis,?_,hle,hlt⟩
    rw [mul_comm]
    exact hN.symm.trans (Finset.prod_sdiff hs).symm

theorem divisorStrict {y : ℕ} (hy : 1 < y) : y < σ 1 y := by
  rw [sigma_one_apply]
  have hh : ({1,y} : Finset ℕ) ⊆ y.divisors := by
    intro d hd
    rw [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
    exact Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d)
    hh (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hy.ne] at h
  omega

theorem perfectBound {n : ℕ} (hn : 0 < n) (hp : σ 1 n = 2*n) :
    2*n < 2^σ 0 n := by
  have h1 : 2*n*(2^σ 0 n-1) < σ 1 n*2^σ 0 n := by
    rw [hp]
    exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by positivity) (by decide)) (by positivity)
  obtain ⟨x,y,hc,hxy,hle,hlt⟩ := (divisorGap hn).resolve_left h1.not_ge
  rw [hxy, isMultiplicative_sigma.map_mul_of_coprime hc,← mul_assoc] at hp
  have hx : 0 < x := Nat.pos_of_ne_zero (fun h => by simp [hxy,h] at hn)
  have hy : 0 < y := Nat.pos_of_ne_zero (fun h => by simp [hxy,h] at hn)
  have he : y = 1 := by
    by_contra h
    have hgt := Nat.mul_lt_mul_of_pos_left (divisorStrict (by omega : 1 < y))
      (by positivity : 0 < 2*x)
    exact (hgt.trans_le (Nat.mul_le_mul_right _ hle)).ne hp.symm
  rw [he,mul_one] at hxy
  rw [hxy] at hlt ⊢
  exact hle.trans_lt hlt

end WallischGap

/- An odd geometric sum of square value forces the exceptional base and
length. Apply the Pell recurrence to the odd half of the special row. -/
namespace SpecialPrime

set_option maxHeartbeats 9000000 in
theorem repunit {r h : ℕ} (hr : 2 ≤ r) (hh : 0 < h)
    (hs : IsSquare (∑ i ∈ Finset.range (2*h+1), r^i)) : r=3 ∧ h=2 := by
  let orbit (r : ℤ) (n : ℕ) : ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ)
    (1,1) (fun _ v => ((2*r-1)*v.1 + 2*(r-1)*v.2,2*r*v.1 + (2*r-1)*v.2)) n
  let px (r : ℤ) (n : ℕ) := (orbit r n).1
  let py (r : ℤ) (n : ℕ) := (orbit r n).2

  have nx (r : ℤ) (n : ℕ) :
      px r (n+1) = (2*r-1)*px r n + 2*(r-1)*py r n := by rfl

  have ny (r : ℤ) (n : ℕ) :
      py r (n+1) = 2*r*px r n + (2*r-1)*py r n := by rfl

  have startX (r : ℤ) : px r 0 = 1 := by rfl
  have startY (r : ℤ) : py r 0 = 1 := by rfl

  have pellNorm (r : ℤ) (n : ℕ) :
      r*(px r n)^2 - (r-1)*(py r n)^2 = 1 := by
    induction n with
    | zero => rw [startX,startY];ring
    | succ n ih =>
      rw [nx,ny]
      linear_combination ih

  have longStep (r : ℤ) (m t : ℕ) :
      let u := r*(px r t)^2 + (r-1)*(py r t)^2
      let v := 2*px r t*py r t
      px r (m+(2*t+1)) = u*px r m+(r-1)*v*py r m ∧
      py r (m+(2*t+1)) = r*v*px r m+u*py r m := by
    induction t generalizing m with
    | zero =>
      simp only [mul_zero,zero_add,startX,startY,nx,ny]
      constructor <;> ring
    | succ t ih =>
      obtain ⟨hx,hy⟩ := ih (m+2)
      rw [show m+(2*(t+1)+1) = (m+2)+(2*t+1) by omega,hx,hy]
      simp only [show m+2=m+1+1 by omega,nx,ny]
      constructor <;> ring

  have compose (r : ℤ) (t j : ℕ) :
      let R := r*(px r t)^2
      px r (t+(2*t+1)*j) = px r t * px R j ∧
      py r (t+(2*t+1)*j) = py r t * py R j := by
    induction j with
    | zero => simp [startX,startY]
    | succ j ih =>
      intro R
      obtain ⟨hx,hy⟩ := ih
      have hR : R-1=(r-1)*(py r t)^2 := by unfold R;linarith only [pellNorm r t]
      rw [Nat.mul_succ,← add_assoc,(longStep r _ t).1,(longStep r _ t).2,hx,hy,nx R,ny R,
        show 2*R-1 = R+(R-1) by ring,hR]
      unfold R
      constructor <;> ring

  have posXY {r : ℤ} (hr : 2 ≤ r) (n : ℕ) :
      1 ≤ px r n ∧ 1 ≤ py r n := by
    induction n with
    | zero => simp [startX,startY]
    | succ n ih =>
      rw [nx,ny]
      obtain ⟨h1,h2⟩ := ih
      constructor <;> nlinarith

  have beyond {r : ℤ} (hr : 2 ≤ r) {n : ℕ} (hn : 0 < n) :
      r < px r n := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨h1,h2⟩ := posXY hr a
    rw [nx]
    nlinarith

  have firstResidue {m : ℕ} {r : ℤ} (h : (r:ZMod m)=0) (n : ℕ) :
      (↑(px r n):ZMod m)=(-1)^n*(2*(n:ZMod m)+1) ∧ (↑(py r n):ZMod m)=(-1)^n := by
    induction n with
    | zero => simp [startX,startY]
    | succ n ih =>
      rw [nx,ny]
      push_cast
      rw [ih.1,ih.2,h,pow_succ]
      constructor <;> ring

  have secondResidue {m : ℕ} {r : ℤ} (h : (r:ZMod m)^2=0) (n : ℕ) :
      3*(↑(px r n):ZMod m)=(-1)^n*(2*(n:ZMod m)+1)*(3-2*r*n*(n+1)) ∧
      3*(↑(py r n):ZMod m)=(-1)^n*(3-6*r*n*(n+1)) := by
    induction n with
    | zero => simp [startX,startY]
    | succ n ih =>
      rw [nx,ny]
      push_cast
      rw [pow_succ]
      obtain ⟨hx,hy⟩ := ih
      constructor
      · linear_combination (2*(r:ZMod m)-1)*hx + 2*(r-1)*hy -
          4*(-1:ZMod m)^n*n*(n+1)*(2*n+4)*h
      · linear_combination 2*(r:ZMod m)*hx + (2*r-1)*hy -
          4*(-1:ZMod m)^n*n*(n+1)*(2*n+4)*h

  have lengthDvd {r : ℤ} {p n : ℕ} (h : (p:ℤ) ∣ r) (hd : (p:ℤ) ∣ px r n) :
      p ∣ 2*n+1 := by
    have hh := (firstResidue ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h) n).1
    have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [hu] at hh
    have h1 := congrArg (fun z => (-1:ZMod p)^n*z) hh
    have hz : (2:ZMod p)*n+1 = 0 := by
      rw [mul_zero,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul] at h1
      exact h1.symm
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast;exact hz)

  have firstIndex {p n : ℕ} {r : ℤ} (_hp : p.Prime) (ho : Odd p)
      (h : (p:ℤ) ∣ r) (hd : (p:ℤ) ∣ px r n) :
      ∃ j : ℕ, n = p/2 + (2*(p/2)+1)*j := by
    obtain ⟨v,hv⟩ := lengthDvd h hd
    have hodd : Odd v := (Nat.odd_mul.mp (show Odd (p*v) by rw [← hv];exact ⟨n,by ring⟩)).2
    obtain ⟨j,hj⟩ := hodd
    refine ⟨j,?_⟩
    rw [Nat.odd_iff] at ho
    have h1 : 2*(p/2)+1=p := by omega
    rw [h1]
    rw [hj,mul_add,mul_one] at hv
    nlinarith

  have badSquare {p r : ℕ} (hpr : p ∣ r) (hp : p.Prime) (ho : Odd p)
      (hd : (p:ℤ)^2 ∣ px r (p/2)) : p=3 := by
    have h1 : (↑(px r (p/2)):ZMod (p^2))=0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
      exact hd
    have h2 : ((↑(r:ℤ):ZMod (p^2)))^2=0 := by
      rw [Int.cast_natCast,← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow_of_dvd hpr 2
    have h5 : (p:ZMod (p^2))*r=0 := by
      rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,pow_two]
      exact mul_dvd_mul_left _ hpr
    have hh := (secondResidue h2 (p/2)).1
    rw [h1,mul_zero,Int.cast_natCast] at hh
    rw [Nat.odd_iff] at ho
    have h3 : 2*(↑(p/2:ℕ):ZMod (p^2))+1=p := by
      have hh' := congrArg (fun n : ℕ => (n:ZMod (p^2))) (show 2*(p/2)+1=p by omega)
      push_cast at hh'
      exact hh'
    rw [h3] at hh
    have hz : (p:ZMod (p^2))*3=0 := by
      have h4 := congrArg (fun z => (-1:ZMod (p^2))^(p/2)*z) hh
      rw [mul_zero,← mul_assoc,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul] at h4
      linear_combination -h4 + 2*(↑(p/2:ℕ):ZMod (p^2))*(↑(p/2:ℕ)+1)*h5
    have hd' : p^2 ∣ p*3 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast;exact hz)
    rw [pow_two] at hd'
    exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
      (Nat.dvd_of_mul_dvd_mul_left hp.pos hd')

  have largeFactor {p x : ℕ} (hp : p.Prime) (hx : p < x)
      (hall : ∀ q : ℕ, q.Prime → q ∣ x → q=p) : p^2 ∣ x := by
    have h₁ : 1 < x := hp.one_lt.trans hx
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd h₁.ne'
    obtain ⟨b,hb⟩ := (show p ∣ x by rw [← hall q hq hqd];exact hqd)
    have hb' : b ≠ 1 := by intro h;rw [h,mul_one] at hb;omega
    obtain ⟨w,hw,hwd⟩ := Nat.exists_prime_and_dvd hb'
    have he := hall w hw (hwd.trans (by rw [hb];exact dvd_mul_left b p))
    rw [hb,pow_two]
    exact mul_dvd_mul_left _ (he ▸ hwd)

  have firstLarge {p n h : ℕ} {r : ℤ} (hp : p.Prime) (ho : Odd p)
      (hr : (p:ℤ) ≤ r) (hx : px r (p/2) ∣ (n:ℤ)^h)
      (hn : (n:ℤ) ∣ r) : (p:ℤ)^2 ∣ px r (p/2) := by
    have h2 := hp.two_le
    have hlt := hr.trans_lt (beyond (r:=r) (by omega) (show 0 < p/2 by omega))
    let x := (px r (p/2)).toNat
    have he : (x:ℤ) = px r (p/2) := Int.toNat_of_nonneg (by omega)
    rw [← he] at hx hlt ⊢
    have hx' : x ∣ n^h := by exact_mod_cast hx
    suffices p^2 ∣ x by exact_mod_cast this
    apply largeFactor hp (by omega)
    intro q hq hqd
    have hqn := hq.dvd_of_dvd_pow (hqd.trans hx')
    have hqr := dvd_trans (show (q:ℤ) ∣ (n:ℤ) by exact_mod_cast hqn) hn
    have hqp := lengthDvd hqr (show (q:ℤ) ∣ px r (p/2) by rw [← he];exact_mod_cast hqd)
    rw [Nat.odd_iff] at ho
    rw [show 2*(p/2)+1=p by omega] at hqp
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp

  have forced {p n i h : ℕ} {r : ℤ} (hp : p.Prime)
      (hr : (p:ℤ) ≤ r) (hpr : (p:ℤ) ∣ r) (hpx : (p:ℤ) ∣ px r i)
      (hx : px r i ∣ (n:ℤ)^h) (hn : (n:ℤ) ∣ r) :
      Odd p ∧ (p:ℤ)^2 ∣ px r (p/2) ∧ ¬(p:ℤ)^2 ∣ r ∧
        ∃ j, i=p/2+(2*(p/2)+1)*j ∧ px (r*px r (p/2)^2) j ∣ (n:ℤ)^h := by
    obtain ⟨b,hb⟩ := lengthDvd hpr hpx
    have ho := (Nat.odd_mul.mp (show Odd (p*b) by rw [← hb];exact ⟨i,by ring⟩)).1
    obtain ⟨j,hj⟩ := firstIndex hp ho hpr hpx
    rw [hj,(compose r (p/2) j).1] at hx
    have hd := firstLarge hp ho hr (dvd_trans (dvd_mul_right _ _) hx) hn
    refine ⟨ho,hd,?_,j,hj,dvd_trans (dvd_mul_left _ _) hx⟩
    intro hd'
    rw [← Nat.cast_pow] at hd hd'
    have ht := lengthDvd hd' hd
    rw [Nat.odd_iff] at ho
    rw [show 2*(p/2)+1=p by omega] at ht
    have hl := Nat.le_of_dvd hp.pos ht
    nlinarith [hp.two_le]

  have pure {r i h : ℕ} (hr : 2 ≤ r) (hh : 0 < h) (he : px r i = (r:ℤ)^h) :
      r=3 ∧ h=2 := by
    have hpr : (r:ℤ) ∣ px r i := by rw [he];exact dvd_pow_self _ hh.ne'
    have hx : px r i ∣ (r:ℤ)^h := by rw [he]
    have hall : ∀ p : ℕ, p.Prime → p ∣ r → p=3 := by
      intro p hp hd
      have hd' : (p:ℤ) ∣ r := by exact_mod_cast hd
      have hl := Nat.le_of_dvd (by omega : 0 < r) hd
      obtain ⟨ho,h2,_⟩ := forced hp (by exact_mod_cast hl) hd' (hd'.trans hpr) hx (dvd_refl _)
      exact badSquare hd hp ho h2
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
    have hp3 := hall p hp hd
    subst p
    have hl := Nat.le_of_dvd (by omega : 0 < r) hd
    have hd' : ((3:ℕ):ℤ) ∣ r := by exact_mod_cast hd
    obtain ⟨_,_,hn,j,hj,hxj⟩ := forced hp (by exact_mod_cast hl) hd' (hd'.trans hpr) hx (dvd_refl _)
    have hr3 : r=3 := by
      by_contra hne
      exact hn (by exact_mod_cast largeFactor hp (show 3 < r by omega) hall)
    subst r
    have hj0 : j=0 := by
      by_contra hne
      let R : ℤ := ↑(3:ℕ)*px (↑(3:ℕ)) (3/2)^2
      have hR : R=(3:ℤ)*9^2 := by rfl
      have hlt := beyond (r:=R) (by rw [hR];norm_num) (Nat.pos_of_ne_zero hne)
      have hz : 1 < (px R j).toNat := by omega
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hz.ne'
      have he' : (q:ℤ) ∣ px R j := by
        rw [← Int.toNat_of_nonneg (show 0 ≤ px R j by omega)]
        exact_mod_cast hqd
      have hq' : q ∣ 3^h := by exact_mod_cast he'.trans hxj
      have hq3 := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq')
      subst q
      have hR3 : ((3:ℕ):ℤ) ∣ R := by rw [hR];norm_num
      have hn' := (forced hp (by rw [hR];norm_num) hR3 he' hxj hR3).2.2.1
      exact hn' (by rw [hR];norm_num)
    rw [hj0] at hj
    have hi : i=0+1 := by omega
    rw [hi,nx,startX,startY] at he
    have he' : (3:ℤ)^h=3^2 := by norm_num at he ⊢;exact he.symm
    exact ⟨rfl,(pow_right_strictMono₀ (by decide : (1:ℤ)<3)).injective he'⟩

  have prevPell {r x y : ℕ} (hr : 2 ≤ r) (hx : 1 < x)
      (he : r*x^2 = (r-1)*y^2+1) :
      ∃ a b : ℕ, 0 < a ∧ a < x ∧ r*a^2 = (r-1)*b^2+1 ∧
        x=(2*r-1)*a+2*(r-1)*b ∧ y=2*r*a+(2*r-1)*b := by
    have hr1 : 1 ≤ r := by omega
    have hxy : x < y := by
      by_contra! h
      have h1 := Nat.mul_le_mul_left (r-1) (Nat.pow_le_pow_left h 2)
      have h2 := congrArg (fun z => z*x^2) (Nat.sub_add_cancel hr1)
      nlinarith only [he,h1,h2,hx]
    have hh : (r-1)*(2*x+1)+1 ≤ x^2 := by
      have hd := Nat.mul_le_mul_left (r-1) (Nat.pow_le_pow_left (show x+1 ≤ y from hxy) 2)
      have h2 := congrArg (fun z => z*x^2) (Nat.sub_add_cancel hr1)
      nlinarith only [he,hd,h2]
    have hx2 : 2*(r-1) < x := by
      by_contra! h
      nlinarith only [Nat.mul_le_mul_right x h,hh,Nat.zero_le (r-1)]
    let a := (2*r-1)*x - 2*(r-1)*y
    let b := (2*r-1)*y - 2*r*x
    have ha : 2*(r-1)*y < (2*r-1)*x := by
      have hh' : (2*(r-1)*y)^2 < ((2*r-1)*x)^2 := by
        zify [hr1,show 1 ≤ 2*r by omega] at he hx ⊢
        have ht : 0 < (x:ℤ)^2+4*((r:ℤ)-1) := by
          have hr' : (2:ℤ) ≤ r := by exact_mod_cast hr
          nlinarith
        nlinarith only [ht,congrArg (fun z => (4:ℤ)*((r:ℤ)-1)*z) he]
      exact lt_of_not_ge fun h => hh'.not_ge (Nat.pow_le_pow_left h 2)
    have hb : 2*r*x < (2*r-1)*y := by
      have hh' : (2*r*x)^2 < ((2*r-1)*y)^2 := by
        have hy2 : 2*r ≤ y := by omega
        zify [hr1,show 1 ≤ 2*r by omega] at he hr hy2 ⊢
        nlinarith only [congrArg (fun z => (4:ℤ)*r*z) he,hr,hy2,
          mul_self_le_mul_self (by positivity) hy2,mul_le_mul_of_nonneg_right hr
            (show 0 ≤ (r:ℤ) by positivity)]
      exact lt_of_not_ge fun h => hh'.not_ge (Nat.pow_le_pow_left h 2)
    have hlt : a < x := by
      have hh' := Nat.mul_lt_mul_of_pos_left hxy (show 0 < 2*(r-1) by omega)
      have h1 : (2*r-1)*x = 2*(r-1)*x+x := by rw [show 2*r-1=2*(r-1)+1 by omega];ring
      unfold a
      omega
    refine ⟨a,b,Nat.sub_pos_of_lt ha,hlt,?_⟩
    unfold a b
    zify [hr1,show 1 ≤ 2*r by omega,ha.le,hb.le] at he ⊢
    refine ⟨?_,?_,?_⟩
    · linear_combination he
    · ring
    · ring

  have pellAll {r x y : ℕ} (hr : 2 ≤ r) (hx : 0 < x)
      (he : r*x^2 = (r-1)*y^2+1) : ∃ i : ℕ, px r i = x ∧ py r i = y := by
    induction x using Nat.strong_induction_on generalizing y with
    | h x ih =>
      by_cases h1 : x=1
      · subst x
        rw [one_pow,mul_one] at he
        have hh : (r-1)*y^2=(r-1)*1 := by omega
        have hy := Nat.eq_of_mul_eq_mul_left (by omega : 0 < r-1) hh
        have hy' : y=1 := by nlinarith
        exact ⟨0,by simp [startX],by simp [hy',startY]⟩
      obtain ⟨a,b,ha,hax,hab,hx',hy'⟩ := prevPell hr (by omega : 1 < x) he
      obtain ⟨i,hi,hj⟩ := ih a hax ha hab
      zify [show 1 ≤ r by omega,show 1 ≤ 2*r by omega] at hx' hy'
      exact ⟨i+1,by rw [nx,hi,hj];exact hx'.symm,by rw [ny,hi,hj];exact hy'.symm⟩

  obtain ⟨y,hy⟩ := hs
  have he := geom_sum_mul_add (r-1) (2*h+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r),hy,← pow_two,pow_succ r (2*h),mul_comm 2 h,pow_mul] at he
  have hp : r*(r^h)^2 = (r-1)*y^2+1 := by nlinarith only [he]
  obtain ⟨i,hi,_⟩ := pellAll hr (pow_pos (by omega : 0 < r) _) hp
  rw [Nat.cast_pow] at hi
  exact pure hr hh hi

theorem squareRow {p h : ℕ} (hp : p.Prime) (hh : 0 < h)
    (hs : IsSquare (σ 1 (p^(2*h)))) : p=3 ∧ h=2 := by
  rw [sigma_one_apply_prime_pow hp] at hs
  exact repunit hp.two_le hh hs

theorem unmatched {x : ℕ} (hx : 0 < x) (hs : ¬IsSquare x) :
    ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ Odd (x.factorization q) := by
  by_contra! hn
  apply hs
  refine ⟨∏ p ∈ x.primeFactors, p ^ (x.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  have hp := Nat.prod_factorization_pow_eq_self hx.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hp
  refine hp.symm.trans (Finset.prod_congr rfl ?_)
  intro p h
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  have he := hn p hp hd
  simp only [Nat.odd_iff] at he
  rw [← pow_add,show x.factorization p / 2 + x.factorization p / 2 = x.factorization p by omega]

theorem fromOdd {x q : ℕ} (ho : Odd (x.factorization q)) : q ∣ x := by
  by_contra h
  rw [Nat.factorization_eq_zero_of_not_dvd h,Nat.odd_iff] at ho
  omega

theorem matchOdd {x y q : ℕ} (hx : 0 < x) (hy : 0 < y) (hs : IsSquare (x*y))
    (ho : Odd (x.factorization q)) : Odd (y.factorization q) := by
  obtain ⟨z,hz⟩ := hs
  have h0 : z ≠ 0 := by intro h;rw [h,mul_zero] at hz;exact (Nat.mul_pos hx hy).ne' hz
  have he := congrArg (fun u : ℕ => u.factorization q) hz
  simp only [Nat.factorization_mul hx.ne' hy.ne',Nat.factorization_mul h0 h0,Finsupp.add_apply] at he
  rw [Nat.odd_iff] at ho ⊢
  omega

theorem oddSigmaOddBase {x : ℕ} (hx : Odd x) :
    Odd (σ 1 x) ↔ Odd (σ 0 x) := by
  rw [sigma_one_apply, sigma_zero_apply, Nat.odd_iff, Nat.odd_iff, Finset.sum_nat_mod]
  have h : ∀ d ∈ x.divisors, d % 2 = 1 :=
    fun d hd => Nat.odd_iff.mp (hx.of_dvd_nat (Nat.mem_divisors.mp hd).1)
  rw [Finset.sum_congr rfl h]
  simp

theorem squareOfOddTau {x : ℕ} (h : Odd (σ 0 x)) : IsSquare x := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => exact ⟨0, by simp⟩
  | prime_pow p i hp =>
    rw [sigma_zero_apply_prime_pow hp, Nat.odd_iff] at h
    exact ⟨p ^ (i / 2), by rw [← pow_add, show i / 2 + i / 2 = i by omega]⟩
  | coprime a b _ _ hab ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at h
    exact (ia h.1).mul (ib h.2)

theorem oddSigmaSquare {x : ℕ} (hx : x ≠ 0) :
    Odd (σ 0 (x ^ 2)) ∧ Odd (σ 1 (x ^ 2)) := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p i hp =>
    rw [← pow_mul]
    have ht : Odd (σ 0 (p ^ (i * 2))) := by
      rw [sigma_zero_apply_prime_pow hp, Nat.odd_iff]; omega
    refine ⟨ht, ?_⟩
    rcases hp.eq_two_or_odd with rfl | ho
    · rw [sigma_one_apply_prime_pow hp, Nat.odd_iff]
      have h := geom_sum_mul_add (1 : ℕ) (i * 2 + 1)
      simp only [Nat.reduceAdd, mul_one, pow_succ] at h
      omega
    · exact (oddSigmaOddBase (Nat.odd_iff.mpr ho).pow).mpr ht
  | coprime a b ha hb hab ia ib =>
    have h₁ := ia (by omega)
    have h₂ := ib (by omega)
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hab.pow 2 2),
      isMultiplicative_sigma.map_mul_of_coprime (hab.pow 2 2)]
    exact ⟨h₁.1.mul h₂.1, h₁.2.mul h₂.2⟩


theorem primeWitness {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (ho : Odd (a+1))
    (he : ¬(p=3 ∧ a=4)) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ σ 1 (p^a) ∧ Odd ((σ 1 (p^a)).factorization q) := by
  rw [Nat.odd_iff] at ho
  have h2 : a=2*(a/2) := by omega
  have hs : ¬IsSquare (σ 1 (p^a)) := by
    intro h
    rw [h2] at h
    obtain ⟨h3,h4⟩ := squareRow hp (by omega : 0 < a/2) h
    exact he ⟨h3,by omega⟩
  obtain ⟨q,hq,hd,he'⟩ := unmatched (sigma_pos _ _ (pow_ne_zero _ hp.ne_zero)) hs
  have hodd : Odd (σ 1 (p^a)) := by
    rw [h2,mul_comm 2,pow_mul]
    exact (oddSigmaSquare (pow_ne_zero _ hp.ne_zero)).2
  exact ⟨q,hq,hodd.of_dvd_nat hd,hd,he'⟩

theorem blockSum (p t m : ℕ) :
    (∑ i ∈ Finset.range (t*m), p^i) =
      (∑ i ∈ Finset.range m, (p^t)^i) * (∑ i ∈ Finset.range t, p^i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ (fun i => (p^t)^i)]
    simp_rw [pow_add p (t*m)]
    rw [← Finset.mul_sum, add_mul, pow_mul]

theorem halfProduct {p b m : ℕ} (hp : p.Prime) (hm : b+1=2*m) :
    σ 1 (p^b)=(p^m+1)*σ 1 (p^(m-1)) ∧ p+1 ∣ σ 1 (p^b) := by
  rw [sigma_one_apply_prime_pow hp,hm]
  constructor
  · rw [mul_comm 2,blockSum,sigma_one_apply_prime_pow hp,Nat.sub_add_cancel (by omega : 1 ≤ m)]
    simp [Finset.sum_range_succ,add_comm]
  · rw [blockSum]
    have h : (∑ i ∈ Finset.range 2, p^i)=p+1 := by simp [Finset.sum_range_succ,add_comm]
    rw [h]
    exact dvd_mul_left _ _

theorem halfOdd {p b m u y : ℕ} (hp : p.Prime) (hop : Odd p) (hm : b+1=2*m)
    (hy : Odd y) (he : σ 1 (p^b)*u=2*y) :
    Odd m ∧ p ≠ 3 ∧ σ 1 (p^(m-1)) * ((p^m+1)/2) * u = y := by
  obtain ⟨hs,hd⟩ := halfProduct hp hm
  have h2 : 2 ∣ p^m+1 := by have := Nat.odd_iff.mp (show Odd (p^m) from hop.pow);omega
  have h4 : ¬4 ∣ σ 1 (p^b) := by
    intro h
    have h' := dvd_mul_of_dvd_left h u
    rw [he] at h'
    rw [Nat.odd_iff] at hy
    omega
  have h3 : p ≠ 3 := by intro h;apply h4;rw [h] at hd ⊢;exact hd
  rw [hs] at he
  have he' : σ 1 (p^(m-1)) * ((p^m+1)/2) * u = y := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2:ℕ))
    rw [← he,← mul_assoc,← mul_assoc,mul_comm 2, mul_assoc _ 2, Nat.mul_div_cancel' h2,
        mul_comm (σ 1 (p^(m-1)))]
  have hodd := (Nat.odd_mul.mp (Nat.odd_mul.mp (he'.symm ▸ hy :
    Odd (σ 1 (p^(m-1)) * ((p^m+1)/2) * u))).1).1
  rw [oddSigmaOddBase hop.pow,sigma_zero_apply_prime_pow hp,Nat.sub_add_cancel (by omega : 1 ≤ m)] at hodd
  exact ⟨hodd,h3,he'⟩

theorem separate {p m q : ℕ} (hp : p.Prime) (hop : Odd p) (hm : 0 < m) (hq : q.Prime)
    (ho : Odd q) (hd : q ∣ σ 1 (p^(m-1))) : ¬q ∣ (p^m+1)/2 := by
  intro h
  have hh := geom_sum_mul_add (p-1) m
  rw [Nat.sub_add_cancel hp.one_lt.le] at hh
  have hd' := dvd_mul_of_dvd_left hd (p-1)
  rw [sigma_one_apply_prime_pow hp,Nat.sub_add_cancel hm] at hd'
  have h1 : q ∣ p^m+1 := by
    have h2 : 2 ∣ p^m+1 := by
      have hh' : Odd (p^m) := hop.pow
      rw [Nat.odd_iff] at hh'
      omega
    rw [← Nat.mul_div_cancel' h2]
    exact dvd_mul_of_dvd_right h _
  rw [← hh,add_assoc] at h1
  have hq2 : q ∣ 2 := (Nat.dvd_add_right hd').mp h1
  have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
  rw [Nat.odd_iff] at ho
  omega

theorem lengthCost {q p m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hm : 1 < m) (hmo : Odd m) (ho : Odd q) (hd : q ∣ σ 1 (p^(m-1))) :
    (q ∣ m ∧ q ∣ p-1) ∨ 2*m.minFac+1 ≤ q := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hd' := hd
  rw [sigma_one_apply_prime_pow hp,Nat.sub_add_cancel hm.le] at hd'
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd'
  push_cast at hz
  by_cases h : (p:ZMod q)=1
  · rw [h] at hz
    left
    refine ⟨(ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hz),?_⟩
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hp.one_lt.le,h,Nat.cast_one,sub_self]
  right
  have he : (p:ZMod q)^m=1 := by
    have h1 := geom_sum_mul (p:ZMod q) m
    rw [hz,zero_mul] at h1
    exact sub_eq_zero.mp h1.symm
  have h0 : (p:ZMod q) ≠ 0 := by
    intro h0
    rw [h0,zero_pow (by omega : m ≠ 0)] at he
    exact zero_ne_one he
  let d := orderOf (p:ZMod q)
  have hdm : d ∣ m := orderOf_dvd_of_pow_eq_one he
  have hdq : d ∣ q-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
  have hd1 : d ≠ 1 := fun e => h (orderOf_eq_one_iff.mp e)
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
  have hl := Nat.minFac_le_of_dvd (by omega : 2 ≤ d) hdm
  have hd2 : 2*d ∣ q-1 := (Nat.coprime_two_left.mpr (hmo.of_dvd_nat hdm)).mul_dvd_of_dvd_of_dvd
    (by rw [Nat.odd_iff] at ho;omega) hdq
  have hh := Nat.le_of_dvd (by have := hq.two_le;omega : 0 < q-1) hd2
  omega

theorem essential {p b m y u : ℕ} (hp : p.Prime) (hop : Odd p)
    (hm : b+1=2*m) (hm1 : 1 < m) (hy : Odd y) (hs : IsSquare y) (hu : 0 < u)
    (he : σ 1 (p^b)*u=2*y) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ y ∧ q ∣ u ∧ Odd (u.factorization q) ∧
      Odd ((σ 1 (p^(m-1))).factorization q) ∧ ¬q ∣ (p^m+1)/2 ∧ m.minFac ≤ q ∧
        ((q ∣ m ∧ q ∣ p-1) ∨ 2*m.minFac+1 ≤ q) := by
  obtain ⟨hmo,hne,h⟩ := halfOdd hp hop hm hy he
  have hml : m-1+1=m := by omega
  obtain ⟨q,hq,ho,hd,hodd⟩ := primeWitness hp (by omega : 0 < m-1)
    (by rw [hml];exact hmo) (fun hh => hne hh.1)
  have hsep := separate hp hop (by omega : 0 < m) hq ho hd
  have ha := sigma_pos 1 _ (pow_ne_zero (m-1) hp.ne_zero)
  have hB : 0 < (p^m+1)/2 := by have := pow_pos hp.pos m;omega
  have hx : Odd ((σ 1 (p^(m-1))*((p^m+1)/2)).factorization q) := by
    rw [Nat.factorization_mul ha.ne' hB.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hsep,add_zero]
    exact hodd
  have hu' := matchOdd (Nat.mul_pos ha hB) hu (by rwa [h]) hx
  have hdu := fromOdd hu'
  have hq' := lengthCost hp hq hm1 hmo ho hd
  refine ⟨q,hq,ho,by rw [← h];exact dvd_mul_of_dvd_right hdu _,hdu,hu',hodd,hsep,?_,hq'⟩
  rcases hq' with hh|hh
  · exact Nat.minFac_le_of_dvd hq.two_le hh.1
  omega

theorem doubleRow (q b j : ℕ) :
    ∃ c : ℕ, 2*(∑ i ∈ Finset.range (j+1), (1+q*b)^i) =
      (j+1)*(2+j*q*b)+q^2*c := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c*(1+q*b)+(j+1)*j*b^2,?_⟩
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ]
    rw [← Finset.sum_mul,pow_zero,mul_add,← mul_assoc,hc]
    ring

theorem stripPrimeLength {q p : ℕ} (hq : q.Prime) (ho : Odd q)
    (hd : q ∣ ∑ i ∈ Finset.range q, p^i) :
    ∃ z : ℕ, q.Coprime z ∧ (∑ i ∈ Finset.range q, p^i) = q*z := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hz : (∑ j ∈ Finset.range q, (p : ZMod q) ^ j) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (∑ j ∈ Finset.range q, p ^ j) q).mpr hd
    simpa only [Nat.cast_sum, Nat.cast_pow] using h
  have hp : (p:ZMod q) = 1 := by
    have h := geom_sum_mul (p:ZMod q) q
    rw [hz,zero_mul,ZMod.pow_card] at h
    exact sub_eq_zero.mp h.symm
  have hv := congrArg ZMod.val hp
  rw [ZMod.val_natCast,ZMod.val_one] at hv
  let b := p/q
  have hpb : p=1+q*b := by rw [← hv];exact (Nat.mod_add_div _ _).symm
  obtain ⟨z,hz'⟩ := hd
  refine ⟨z,hq.coprime_iff_not_dvd.mpr ?_,hz'⟩
  obtain ⟨c,hc⟩ := doubleRow q b (q-1)
  rw [Nat.sub_add_cancel hq.one_lt.le,← hpb,hz'] at hc
  have hh : 2*z=2+q*((q-1)*b+c) := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    calc
      _ = 2*(q*z) := by ring
      _ = _ := hc.trans (by ring)
  intro hd'
  have hh' := dvd_mul_of_dvd_right hd' 2
  rw [hh] at hh'
  have ht : q ∣ 2 := (Nat.dvd_add_left (dvd_mul_right q _)).mp hh'
  have h2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ht
  rw [Nat.odd_iff] at ho
  omega

theorem nearDivisor {q p t : ℕ} (hq : q.Prime) (ho : Odd q) (ht : 0 < t)
    (hc : (p:ZMod q) = 1) :
    ∃ d y : ℕ, d ∣ t ∧ q.Coprime y ∧ (∑ i ∈ Finset.range t, p^i) = d*y := by
  induction t using Nat.strong_induction_on generalizing p with
  | h t ih =>
    by_cases hd : q ∣ t
    · obtain ⟨j,hj⟩ := hd
      have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => by rw [hj,h,mul_zero] at ht;omega)
      have hjt : j < t := by rw [hj];exact lt_mul_of_one_lt_left hj0 hq.one_lt
      have hcj : (↑(p^q):ZMod q) = 1 := by rw [Nat.cast_pow,hc,one_pow]
      obtain ⟨d,y,hd,hy,he⟩ := ih j hjt (p:=p^q) hj0 hcj
      rw [hj,blockSum,he]
      by_cases hv : q ∣ ∑ i ∈ Finset.range q, p^i
      · obtain ⟨z,hz,hz'⟩ := stripPrimeLength hq ho hv
        refine ⟨q*d,y*z,Nat.mul_dvd_mul (dvd_refl q) hd,hy.mul_right hz,?_⟩
        rw [hz'];ring
      exact ⟨d,y*(∑ i ∈ Finset.range q, p^i),hd.trans (dvd_mul_left j q),
        hy.mul_right (hq.coprime_iff_not_dvd.mpr hv),mul_assoc _ _ _⟩
    refine ⟨1,_,one_dvd _,hq.coprime_iff_not_dvd.mpr ?_,(one_mul _).symm⟩
    intro h
    apply hd
    rw [← ZMod.natCast_eq_zero_iff] at h ⊢
    simpa [Nat.cast_sum,hc] using h

theorem shiftGeom {r a : ℕ} (hr : r.Prime) :
    σ 1 (r^(a+1)) = r * σ 1 (r^a) + 1 := by
  rw [sigma_one_apply_prime_pow hr,sigma_one_apply_prime_pow hr,Finset.sum_range_succ']
  simp_rw [pow_succ']
  rw [← Finset.mul_sum,pow_zero]

theorem remainsOne {r : ℕ} (hr : r.Prime) (a : ℕ) :
    (σ 1 (r^a):ZMod r) = 1 := by
  cases a with
  | zero => simp
  | succ a =>
    rw [shiftGeom hr,Nat.cast_add,Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl r),zero_mul,zero_add,Nat.cast_one]

theorem backPower {r a p b : ℕ} (hr : r.Prime) (ho : Odd r) (ha : 2 ≤ a)
    (hp : p.Prime) (hd : r^a ∣ σ 1 (p^b)) {e : ℕ} (he : σ 1 (r^a) = p^e) :
    r^(a-1) ∣ b+1 ∧ r^a ∣ (b+1)^2 := by
  have h1 : (p:ZMod (r^a))^(b+1) = 1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [sigma_one_apply_prime_pow hp,Nat.cast_sum] at hh
    simp only [Nat.cast_pow] at hh
    have hg := geom_sum_mul (p:ZMod (r^a)) (b+1)
    rw [hh,zero_mul] at hg
    exact sub_eq_zero.mp hg.symm
  have h2 : (σ 1 (r^a):ZMod (r^a))^(b+1) = 1 := by
    rw [he,Nat.cast_pow,← pow_mul,mul_comm e,pow_mul,h1,one_pow]
  have h3 := geom_sum_mul (σ 1 (r^a):ZMod (r^a)) (b+1)
  rw [h2,sub_self] at h3
  let t := σ 1 (r^(a-1))
  let G := ∑ j ∈ Finset.range (b+1), (σ 1 (r^a))^j
  have h4 : σ 1 (r^a) = r*t+1 := by
    have h := shiftGeom hr (a:=a-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at h
    exact h
  have h5 : r^a ∣ G*(r*t) := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h6 : (σ 1 (r^a):ZMod (r^a))-1 = (↑(r*t:ℕ):ZMod (r^a)) := by
      rw [h4,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    rw [h6] at h3
    unfold G
    rw [Nat.cast_mul,Nat.cast_sum]
    simp_rw [Nat.cast_pow]
    exact h3
  have htc : r.Coprime t := by
    rw [hr.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff]
    have : Fact r.Prime := ⟨hr⟩
    rw [show (t:ZMod r)=1 from remainsOne hr (a-1)]
    exact one_ne_zero
  rw [← mul_assoc] at h5
  have h7 := (htc.pow_left _).dvd_of_dvd_mul_right h5
  have h8 : r^(a-1) ∣ G := by
    apply Nat.dvd_of_mul_dvd_mul_right hr.pos
    rwa [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ a)]
  obtain ⟨d,u,hdu,hco,hg⟩ := nearDivisor hr ho (Nat.succ_pos b) (remainsOne hr a)
  change G=d*u at hg
  rw [hg] at h8
  have h9 := ((hco.pow_left _).dvd_of_dvd_mul_right h8).trans hdu
  refine ⟨h9,?_⟩
  exact (pow_dvd_pow r (by omega : a ≤ (a-1)*2)).trans
    (by rw [pow_mul];exact pow_dvd_pow_of_dvd h9 2)

theorem larger {n : ℕ} (hn : 1 < n) : n < σ 1 n := by
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
  have hn' : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  have hi : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro x h
    simp at h
    rcases h with rfl|rfl
    · exact h1
    exact hn'
  rw [sigma_one_apply]
  apply lt_of_lt_of_le _ (Finset.sum_le_sum_of_subset (f:=fun d => d) hi)
  rw [Finset.sum_insert (by simpa using hn.ne),Finset.sum_singleton]
  omega

theorem backAll {y p b c : ℕ} (hy : 0 < y) (ho : Odd y) (ht : Odd (σ 0 y))
    (hp : p.Prime) (hd : y ∣ σ 1 (p^b)) (he : σ 1 y ∣ p^c) :
    y ∣ (b+1)^2 := by
  induction y using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow r a hr =>
    by_cases ha : a=0
    · simp [ha]
    have hro : Odd r := ho.of_dvd_nat (dvd_pow_self r ha)
    rw [sigma_zero_apply_prime_pow hr,Nat.odd_iff] at ht
    obtain ⟨e,_,he'⟩ := (Nat.dvd_prime_pow hp).mp he
    exact (backPower hr hro (by omega : 2 ≤ a) hp hd he').2
  | coprime a d ha hd' hc ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hc,Nat.odd_mul] at ht
    rw [isMultiplicative_sigma.map_mul_of_coprime hc] at he
    rw [Nat.odd_mul] at ho
    exact hc.mul_dvd_of_dvd_of_dvd
      (ia (by omega) ho.1 ht.1 ((dvd_mul_right _ _).trans hd) ((dvd_mul_right _ _).trans he))
      (ib (by omega) ho.2 ht.2 ((dvd_mul_left _ _).trans hd) ((dvd_mul_left _ _).trans he))

theorem smallSquare {p b : ℕ} (hp : 3 ≤ p) (hb : 1 ≤ b) : (b+1)^2 < 2*p^b := by
  induction b, hb using Nat.le_induction with
  | base => rw [pow_one];nlinarith
  | succ b hb ih =>
    rw [pow_succ p]
    nlinarith only [ih,hb,Nat.mul_le_mul_left (p^b) hp, Nat.mul_le_mul hb hb]

theorem strongSpecial {p b y : ℕ} (hp : p.Prime) (hop : Odd p) (hb : Odd b)
    (hy : 0 < y) (hyo : Odd y) (hc : p.Coprime y) (he : (p^b*y).Perfect) :
    ∃ u : ℕ, Odd u ∧ 3 ≤ u ∧ σ 1 y = p^b*u ∧ σ 1 (p^b)*u = 2*y ∧ 3*p^b < 2*y := by
  have hp0 := hp.pos
  have hp3 : 3 ≤ p := by have := hp.two_le;rw [Nat.odd_iff] at hop;omega
  have hb0 : 1 ≤ b := by rw [Nat.odd_iff] at hb;omega
  have h0 : σ 1 (p^b)*σ 1 y = 2*(p^b*y) := by
    have hh := (Nat.perfect_iff_sum_divisors_eq_two_mul
      (by positivity : 0 < p^b*y)).mp he
    rwa [← sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _)] at hh
  have hcp : (p^b).Coprime (σ 1 (p^b)) := by
    apply Nat.Coprime.pow_left
    rw [hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,remainsOne hp]
    have : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero
  have h1 : p^b ∣ σ 1 y := hcp.dvd_of_dvd_mul_left
    (by rw [h0];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨u,hu⟩ := h1
  have h2 : σ 1 (p^b)*u = 2*y := by
    rw [hu] at h0
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp0 b)
    exact (Eq.trans (by ring) (h0.trans (by ring)))
  have hbe : 2 ∣ b+1 := by rw [Nat.odd_iff] at hb;omega
  have he2 : 2 ∣ σ 1 (p^b) := by
    rw [← even_iff_two_dvd,← Nat.not_odd_iff_even,oddSigmaOddBase (hop.pow),sigma_zero_apply_prime_pow hp]
    exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hbe)
  have huodd : Odd u := by
    rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
    intro h
    have h4 : 4 ∣ 2*y := h2 ▸ Nat.mul_dvd_mul he2 h
    rw [Nat.odd_iff] at hyo
    omega
  have hlt : p^b < σ 1 (p^b) := larger (one_lt_pow₀ hp.one_lt (by omega))
  have hne : u ≠ 1 := by
    intro hu1
    rw [hu1,mul_one] at hu h2
    have ht := (oddSigmaOddBase hyo).mp (show Odd (σ 1 y) by rw [hu];exact hop.pow)
    have h3 := backAll (b:=b) hy hyo ht hp (by rw [h2];exact dvd_mul_left _ _) (dvd_of_eq hu)
    have h4 : 4 ∣ (b+1)^2 := by rw [pow_two];exact Nat.mul_dvd_mul hbe hbe
    have hc4 : (4:ℕ).Coprime y := by
      simpa only [show (2:ℕ)^2=4 by decide] using (Nat.coprime_two_left.mpr hyo).pow_left 2
    have h5 := Nat.le_of_dvd (by positivity) (hc4.mul_dvd_of_dvd_of_dvd h4 h3)
    have h6 := smallSquare hp3 hb0
    omega
  have hu3 : 3 ≤ u := by rw [Nat.odd_iff] at huodd;omega
  refine ⟨u,huodd,hu3,hu,h2,?_⟩
  rw [← h2,mul_comm 3]
  exact (Nat.mul_le_mul_left _ hu3).trans_lt (Nat.mul_lt_mul_of_pos_right hlt (by omega))

theorem specialBound {p b m y : ℕ} (hp : p.Prime) (hop : Odd p) (hb : Odd b)
    (hy : 0 < y) (hyo : Odd y) (hc : p.Coprime y) (he : (p^b*y).Perfect)
    (hm : b+1=2*m) (hm1 : 1 < m) :
    ∃ u q : ℕ, Odd u ∧ 3 ≤ u ∧ σ 1 y = p^b*u ∧ σ 1 (p^b)*u = 2*y ∧
      q.Prime ∧ Odd q ∧ q ∣ y ∧ q ∣ u ∧ Odd (u.factorization q) ∧
      Odd ((σ 1 (p^(m-1))).factorization q) ∧ ¬q ∣ (p^m+1)/2 ∧
      ((q ∣ m ∧ q ∣ p-1) ∨ 2*m.minFac+1 ≤ q) ∧
      m.minFac ≤ q ∧ m.minFac*p^b < 2*y ∧
      (m.Coprime (p-1) → (2*m.minFac+1)*p^b < 2*y) := by
  obtain ⟨u,hu,hu3,hs,hg,_⟩ := strongSpecial hp hop hb hy hyo hc he
  have hty := (oddSigmaOddBase hyo).mp (show Odd (σ 1 y) by rw [hs];exact hop.pow.mul hu)
  obtain ⟨q,hq,ho,hqy,hqu,hv,hv',hn,hl,hcase⟩ :=
    essential hp hop hm hm1 hyo (squareOfOddTau hty) (by omega) hg
  have hqle := Nat.le_of_dvd (by omega : 0 < u) hqu
  have hlt : p^b < σ 1 (p^b) := larger (one_lt_pow₀ hp.one_lt (by omega))
  have hqbound : q*p^b < 2*y := by
    rw [← hg,mul_comm q]
    exact (Nat.mul_le_mul_left _ hqle).trans_lt (Nat.mul_lt_mul_of_pos_right hlt (by omega))
  refine ⟨u,q,hu,hu3,hs,hg,hq,ho,hqy,hqu,hv,hv',hn,hcase,hl,
    (Nat.mul_le_mul_right _ hl).trans_lt hqbound,?_⟩
  intro hcp
  rcases hcase with ⟨h1,h2⟩|h2
  · have hgcd := Nat.dvd_gcd h1 h2
    rw [hcp.gcd_eq_one] at hgcd
    exact False.elim (hq.ne_one (Nat.eq_one_of_dvd_one hgcd))
  exact (Nat.mul_le_mul_right _ h2).trans_lt hqbound


/- Impose size, simultaneous exact orders, missing prime constraints and
the special prime cofactor restrictions on the same integer. -/
set_option maxHeartbeats 9000000 in
theorem necessary {n : ℕ} (hn : 0<n) (ho : Odd n) (he : n.Perfect) :
    (2*n < 2^σ 0 n) ∧
    (∀ r ∈ n.primeFactors, ∀ l i : ℕ, l.Prime → l^(i+1) ∣ n.factorization r+1 →
      r^(l^i*(l-1)) ≤ l*∏ q ∈ (n.primeFactors.erase r).filter
        (fun q => orderOf (r:ZMod q) = l^(i+1)), q^n.factorization q) ∧
    (∀ r ∈ n.primeFactors, ∀ D : Finset ℕ,
      (∀ d ∈ D, d ∣ n.factorization r+1 ∧ ∃ l i : ℕ, l.Prime ∧ d=l^(i+1)) →
        D.card+1 ≤ n.primeFactors.card) ∧
    (∀ l : ℕ, l.Prime → Odd l → ¬ l ∣ n → ∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ r ∈ U, l ∣ n.factorization r+1) → U.Nonempty →
      (∏ r ∈ U, r^(n.factorization r)) *
        (∏ r ∈ U, r^((n.factorization r+1)/l*(l-1))) < n) ∧
    ∀ t b y : ℕ, t.Prime → Odd t → Odd b → 0 < y → Odd y → t.Coprime y → n=t^b*y →
      (∃ u : ℕ, Odd u ∧ 3 ≤ u ∧ σ 1 y = t^b*u ∧ σ 1 (t^b)*u = 2*y ∧ 3*t^b < 2*y) ∧
      (∀ l c : ℕ, l.Prime → σ 0 y ∣ l^c → l ∣ n) ∧
      ∀ j : ℕ, b+1=2*j → 1 < j →
        ∃ u q : ℕ, Odd u ∧ 3 ≤ u ∧ σ 1 y = t^b*u ∧ σ 1 (t^b)*u = 2*y ∧
          q.Prime ∧ Odd q ∧ q ∣ y ∧ q ∣ u ∧ Odd (u.factorization q) ∧
          Odd ((σ 1 (t^(j-1))).factorization q) ∧ ¬q ∣ (t^j+1)/2 ∧
          ((q ∣ j ∧ q ∣ t-1) ∨ 2*j.minFac+1 ≤ q) ∧
          j.minFac ≤ q ∧ j.minFac*t^b < 2*y ∧
          (j.Coprime (t-1) → (2*j.minFac+1)*t^b < 2*y) := by
  let piece (r l i : ℕ) := ∑ j ∈ Finset.range l, (r^(l^i))^j

  have pieceDvd {r l i a : ℕ} (hr : r.Prime) (hd : l^(i+1) ∣ a+1) :
      piece r l i ∣ σ 1 (r^a) := by
    obtain ⟨u,hu⟩ := hd
    rw [sigma_one_apply_prime_pow hr,hu,blockSum,pow_succ,blockSum r (l^i)]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

  have pieceOrder {r l i q : ℕ} (hl : l.Prime) (hq : q.Prime) (hql : q ≠ l)
      (hd : q ∣ piece r l i) :
      orderOf (r:ZMod q) = l^(i+1) ∧ l^(i+1) ∣ q-1 ∧ ¬q ∣ r := by
    let _ : Fact q.Prime := ⟨hq⟩
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    unfold piece at hz
    push_cast at hz
    have hg := geom_sum_mul ((r:ZMod q)^(l^i)) l
    rw [hz,zero_mul,← pow_mul,← pow_succ] at hg
    have he := sub_eq_zero.mp hg.symm
    have hne : (r:ZMod q)^(l^i) ≠ 1 := by
      intro hh
      rw [hh] at hz
      have hd' := (ZMod.natCast_eq_zero_iff l q).mp (by simpa using hz)
      exact hql ((Nat.prime_dvd_prime_iff_eq hq hl).mp hd')
    have hl0 := hl.pos
    have hr0 : (r:ZMod q) ≠ 0 := by
      intro hh
      rw [hh,zero_pow (by positivity : l^(i+1) ≠ 0)] at he
      exact zero_ne_one he
    have hh : orderOf (r:ZMod q) = l^(i+1) := by
      obtain ⟨b,hb,hbo⟩ := (Nat.dvd_prime_pow hl).mp (orderOf_dvd_of_pow_eq_one he)
      rcases hb.eq_or_lt with h|h
      · rwa [h] at hbo
      have ho : orderOf (r:ZMod q) ∣ l^i := by rw [hbo];exact pow_dvd_pow _ (by omega)
      exact False.elim (hne (orderOf_dvd_iff_pow_eq_one.mp ho))
    refine ⟨hh,?_,mt (ZMod.natCast_eq_zero_iff _ _).mpr hr0⟩
    rw [← hh]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hr0)

  have pieceLarge {r l : ℕ} (hr : 2 ≤ r) (hl : 2 ≤ l) (i : ℕ) :
      l < piece r l i ∧ r^(l^i*(l-1)) ≤ piece r l i := by
    have hr0 : 1 < r := hr
    have hl0 : 0 < l := by omega
    have hx := one_lt_pow₀ hr0 (by positivity : l^i ≠ 0)
    unfold piece
    refine ⟨?_,?_⟩
    · have hs : l = ∑ _ ∈ Finset.range l, (1:ℕ) := by simp
      conv_lhs => rw [hs]
      exact Finset.sum_lt_sum (fun j _ => Nat.one_le_pow _ _ (by omega))
        ⟨1,Finset.mem_range.mpr hl,by simpa using hx⟩
    rw [pow_mul]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : l-1 < l))

  have rows {x k : ℕ} (hx : 0 < x) (U : Finset ℕ) (hpr : ∀ p ∈ U, Nat.Prime p) (hU : x.primeFactors ⊆ U) :
      σ 1 (x^k) = ∏ p ∈ U, σ 1 (p^(x.factorization p*k)) := by
    induction x using Nat.recOnPrimeCoprime with
    | zero => omega
    | prime_pow p a hp =>
      by_cases ha : a = 0
      · simp [ha]
      have hpU := hU (Nat.mem_primeFactors.mpr ⟨hp,dvd_pow_self _ ha,pow_ne_zero _ hp.ne_zero⟩)
      rw [Finset.prod_eq_single_of_mem p hpU]
      · rw [← pow_mul,Nat.factorization_pow,Finsupp.smul_apply,hp.factorization,
          Finsupp.single_eq_same,smul_eq_mul,mul_one]
      intro r _ hr
      rw [Nat.factorization_pow,Finsupp.smul_apply,hp.factorization,Finsupp.single_eq_of_ne hr]
      simp
    | coprime a b ha hb hc ia ib =>
      have hU' := hU
      rw [Nat.primeFactors_mul (by omega) (by omega)] at hU'
      have hA : a.primeFactors ⊆ U := Finset.Subset.trans Finset.subset_union_left hU'
      have hB : b.primeFactors ⊆ U := Finset.Subset.trans Finset.subset_union_right hU'
      rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _),
        ia (by omega) hA,ib (by omega) hB,← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro p hpU
      rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
      have hp := hpr p hpU
      by_cases hd : p ∣ a
      · have hh := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd)
        simp [Nat.factorization_eq_zero_of_not_dvd hh]
      simp [Nat.factorization_eq_zero_of_not_dvd hd]

  have twoStrip {r i : ℕ} (h : i ≠ 0) : ¬4 ∣ piece r 2 i := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    have he : piece r 2 (a+1) = 1+(r^(2^a))^2 := by
      simp [piece,Finset.sum_range_succ,pow_succ 2 a,pow_mul]
    rw [he]
    rcases Nat.even_or_odd (r^(2^a)) with ⟨v,hv⟩|⟨v,hv⟩
    · rw [hv,show 1+(v+v)^2 = 1+4*v^2 by ring]
      omega
    rw [hv,show 1+(2*v+1)^2 = 2+4*(v*v+v) by ring]
    omega

  have cleanPiece {r l i : ℕ} (hl : l.Prime) (hr : 2 ≤ r)
      (h : l = 2 → i = 0 → ¬4 ∣ piece r l i) :
      ∃ M : ℕ, M ∣ piece r l i ∧ 1 < M ∧ r^(l^i*(l-1)) ≤ l*M ∧
        ∀ q : ℕ, q.Prime → q ∣ M → orderOf (r:ZMod q) = l^(i+1) ∧ l^(i+1) ∣ q-1 ∧ ¬q ∣ r := by
    obtain ⟨h1,h2⟩ := pieceLarge hr hl.two_le i
    have h3 : ∃ M : ℕ, M ∣ piece r l i ∧ l.Coprime M ∧ piece r l i ≤ l*M := by
      by_cases hd : l ∣ piece r l i
      · rcases hl.eq_two_or_odd with he|ho
        · subst l
          have h4 : ¬4 ∣ piece r 2 i := by
            by_cases hi : i=0
            · exact h rfl hi
            exact twoStrip hi
          obtain ⟨m,hm⟩ := hd
          refine ⟨m,hm.symm ▸ dvd_mul_left _ _,Nat.prime_two.coprime_iff_not_dvd.mpr ?_,hm.le⟩
          intro h'
          rw [hm] at h4
          exact h4 (Nat.mul_dvd_mul (dvd_refl 2) h')
        obtain ⟨m,hm,hm'⟩ := stripPrimeLength hl (Nat.odd_iff.mpr ho) hd
        exact ⟨m,by rw [show piece r l i=l*m from hm'];exact dvd_mul_left _ _,hm,le_of_eq hm'⟩
      exact ⟨_,dvd_refl _,hl.coprime_iff_not_dvd.mpr hd,Nat.le_mul_of_pos_left _ hl.pos⟩
    obtain ⟨M,hd,hc,hb⟩ := h3
    refine ⟨M,hd,?_,h2.trans hb,?_⟩
    · by_contra! hm
      have := hb.trans (Nat.mul_le_mul_left _ hm)
      omega
    intro q hq hqm
    exact pieceOrder hl hq (by intro hq';subst q;exact hl.coprime_iff_not_dvd.mp hc hqm)
      (hqm.trans hd)

  have pieceMass {n r l i : ℕ} (hr : r ∈ n.primeFactors) (hl : l.Prime)
      (hd : l^(i+1) ∣ n.factorization r+1) (hx : l^(i+1) ≠ 2 ∨ ¬4 ∣ σ 1 n) :
      ∃ M : ℕ, M ∣ σ 1 n ∧ M ∣ σ 1 (r^(n.factorization r)) ∧ 1 < M ∧
        r^(l^i*(l-1)) ≤ l*M ∧
        ∀ q : ℕ, q.Prime → q ∣ M → orderOf (r:ZMod q) = l^(i+1) ∧ l^(i+1) ∣ q-1 ∧ ¬q ∣ r := by
    have hp := Nat.prime_of_mem_primeFactors hr
    have hn := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hr).2.2
    have hs : σ 1 (r^(n.factorization r)) ∣ σ 1 n := by
      have hh := rows (k:=1) hn n.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h)
        (Finset.Subset.refl _)
      simp only [pow_one,mul_one] at hh
      rw [hh]
      exact Finset.dvd_prod_of_mem (fun q => σ 1 (q^n.factorization q)) hr
    have hb := pieceDvd hp hd
    obtain ⟨M,hM,h1,h2,h3⟩ := cleanPiece (i:=i) hl hp.two_le (by
      intro h hi h4
      exact hx.elim (fun hne => hne (by simp [h,hi])) (fun hne => hne ((h4.trans hb).trans hs)))
    exact ⟨M,(hM.trans hb).trans hs,hM.trans hb,h1,h2,h3⟩

  have oddMass {n r l i : ℕ} (hn : 0 < n) (ho : Odd n) (he : n.Perfect)
      (hr : r ∈ n.primeFactors) (hl : l.Prime) (hd : l^(i+1) ∣ n.factorization r+1) :
      ∃ M : ℕ, M ∣ n ∧ M ∣ σ 1 (r^(n.factorization r)) ∧ 1 < M ∧
        r^(l^i*(l-1)) ≤ l*M ∧
        ∀ q : ℕ, q.Prime → q ∣ M → orderOf (r:ZMod q) = l^(i+1) ∧ l^(i+1) ∣ q-1 ∧ ¬q ∣ r := by
    have hs : σ 1 n = 2*n := by
      rw [sigma_one_apply];exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp he
    have h4 : ¬4 ∣ σ 1 n := by
      rw [hs]
      rw [Nat.odd_iff] at ho
      omega
    obtain ⟨M,hM,h1,h2,h3,h4'⟩ := pieceMass hr hl hd (.inr h4)
    have hm : M.Coprime 2 := by
      rw [Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd]
      intro h
      have hv := (h4' 2 Nat.prime_two h).2.1
      have hh := one_lt_pow₀ hl.one_lt (Nat.succ_ne_zero i)
      exact hh.not_ge (Nat.le_of_dvd (by decide) hv)
    rw [hs] at hM
    exact ⟨M,hm.dvd_of_dvd_mul_left hM,h1,h2,h3,h4'⟩

  have takeAll {n M : ℕ} (hn : 0 < n) (hm : M ∣ n) (P : ℕ → Prop) [DecidablePred P]
      (h : ∀ q : ℕ, q.Prime → q ∣ M → P q) :
      M ∣ ∏ q ∈ n.primeFactors.filter P, q^n.factorization q := by
    have hcop : M.Coprime (∏ q ∈ n.primeFactors \ n.primeFactors.filter P, q^n.factorization q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hq
      have hp := Nat.prime_of_mem_primeFactors h1
      exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
        h2 (Finset.mem_filter.mpr ⟨h1,h q hp hd⟩))).symm.pow_right _
    apply hcop.dvd_of_dvd_mul_left
    have hx := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hx
    rw [Finset.prod_sdiff (Finset.filter_subset _ _),hx]
    exact hm

  have oddWeight {n r l i : ℕ} (hn : 0 < n) (ho : Odd n) (he : n.Perfect)
      (hr : r ∈ n.primeFactors) (hl : l.Prime) (hd : l^(i+1) ∣ n.factorization r+1) :
      r^(l^i*(l-1)) ≤ l*∏ q ∈ (n.primeFactors.erase r).filter
        (fun q => orderOf (r:ZMod q) = l^(i+1)), q^n.factorization q := by
    obtain ⟨M,hM,_,_,h3,h4⟩ := oddMass hn ho he hr hl hd
    classical
    let P (q : ℕ) := q ≠ r ∧ orderOf (r:ZMod q) = l^(i+1)
    have hS : (n.primeFactors.erase r).filter (fun q => orderOf (r:ZMod q) = l^(i+1)) =
        n.primeFactors.filter P := by
      ext q
      simp only [P,Finset.mem_filter,Finset.mem_erase]
      tauto
    rw [hS]
    refine h3.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd ?_ (takeAll hn hM P ?_)))
    · exact Finset.prod_pos (fun q h =>
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos _)
    intro q hp hq
    obtain ⟨hj,_,hneq⟩ := h4 q hp hq
    exact ⟨by intro h;exact hneq (dvd_of_eq h),hj⟩

  have oddDistinct {n r : ℕ} (hn : 0 < n) (ho : Odd n) (he : n.Perfect)
      (hr : r ∈ n.primeFactors) (D : Finset ℕ)
      (hD : ∀ d ∈ D, d ∣ n.factorization r+1 ∧ ∃ l i : ℕ, l.Prime ∧ d=l^(i+1)) :
      D.card+1 ≤ n.primeFactors.card := by
    have hi : D ⊆ (n.primeFactors.erase r).image (fun q => orderOf (r:ZMod q)) := by
      intro d h
      obtain ⟨hd,l,i,hl,rfl⟩ := hD d h
      obtain ⟨M,hM,_,hm,_,h4⟩ := oddMass hn ho he hr hl hd
      obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd hm.ne'
      obtain ⟨h1,_,h2⟩ := h4 q hq hqm
      exact Finset.mem_image.mpr ⟨q,Finset.mem_erase.mpr
        ⟨fun h => h2 (dvd_of_eq h),Nat.mem_primeFactors.mpr ⟨hq,hqm.trans hM,hn.ne'⟩⟩,h1⟩
    have hh := (Finset.card_le_card hi).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem hr] at hh
    have ht := Finset.card_pos.mpr (show n.primeFactors.Nonempty from ⟨_,hr⟩)
    omega

  let box (n l r : ℕ) := ∑ j ∈ Finset.range l, (r^((n.factorization r+1)/l))^j

  have chunks {n l : ℕ} (hn : 0 < n) (hl : l.Prime) (U : Finset ℕ)
      (hu : U ⊆ n.primeFactors) (hd : ∀ r ∈ U, l ∣ n.factorization r+1)
      (hx : ¬ l ∣ σ 1 n) :
      let C := ∏ r ∈ U, box n l r
      let A := ∏ r ∈ U, r^(n.factorization r)
      C ∣ σ 1 n ∧ A.Coprime C ∧ C.Coprime 2 ∧
        (∀ q : ℕ, q.Prime → q ∣ C → l ∣ q-1 ∧ q ∉ U) ∧
        (∀ r ∈ U, r^((n.factorization r+1)/l*(l-1)) < box n l r) := by
    intro C A
    have h1 (r) (hr : r ∈ U) : box n l r ∣ σ 1 (r^n.factorization r) := by
      rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors (hu hr))]
      let d := (n.factorization r+1)/l
      have he : n.factorization r+1=d*l := (Nat.div_mul_cancel (hd r hr)).symm
      calc
        box n l r ∣ ∑ j ∈ Finset.range (d*l), r^j := by rw [blockSum];exact dvd_mul_right _ _
        _ = _ := by rw [← he]
    have hC : C ∣ σ 1 n := by
      have hh := rows (k:=1) hn n.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h)
        (Finset.Subset.refl _)
      simp only [pow_one,mul_one] at hh
      rw [hh,← Finset.prod_sdiff hu]
      exact dvd_mul_of_dvd_right (Finset.prod_dvd_prod_of_dvd (box n l) (fun r => σ 1 (r^n.factorization r)) h1) _
    have hlimit (r) (hr : r ∈ U) : ¬l ∣ r-1 := by
      intro h
      have hp := Nat.prime_of_mem_primeFactors (hu hr)
      have hv := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rw [Nat.cast_sub hp.one_lt.le,Nat.cast_one] at hv
      have hv' := sub_eq_zero.mp hv
      apply hx
      suffices l ∣ box n l r from (this.trans (Finset.dvd_prod_of_mem (box n l) hr)).trans hC
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simp [box,Nat.cast_sum,hv']
    have hforce (q : ℕ) (hq : q.Prime) (hdq : q ∣ C) : l ∣ q-1 ∧ q ∉ U := by
      have hne : q ≠ l := by intro h;subst q;exact hx (hdq.trans hC)
      have hex : ∃ r ∈ U, q ∣ box n l r := by
        by_contra! hn'
        refine (hq.coprime_iff_not_dvd.mp ?_) hdq
        unfold C
        rw [Nat.coprime_prod_right_iff]
        exact fun r h => hq.coprime_iff_not_dvd.mpr (hn' r h)
      obtain ⟨r,hr,hr'⟩ := hex
      have hd' : q ∣ piece (r^((n.factorization r+1)/l)) l 0 := by
        simpa only [box,piece,pow_zero,pow_one] using hr'
      have hq' := (pieceOrder hl hq hne hd').2.1
      rw [pow_one] at hq'
      exact ⟨hq',fun h => hlimit _ h hq'⟩
    refine ⟨hC,?_,?_,hforce,?_⟩
    · unfold A
      rw [Nat.coprime_prod_left_iff]
      intro r hr
      have hp := Nat.prime_of_mem_primeFactors (hu hr)
      exact (hp.coprime_iff_not_dvd.mpr (fun h => (hforce _ hp h).2 hr)).pow_left _
    · rw [Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd]
      intro h
      exact hl.not_dvd_one (hforce _ Nat.prime_two h).1
    intro r hr
    let x := r^((n.factorization r+1)/l)
    change r^(_*_) < ∑ j ∈ Finset.range l, x^j
    rw [pow_mul]
    have he : l-1+1 = l := Nat.sub_add_cancel hl.one_lt.le
    have heq : (∑ j ∈ Finset.range l, x^j) =
        (∑ j ∈ Finset.range (l-1), x^j)+x^(l-1) :=
      by have hh := Finset.sum_range_succ (fun j => x^j) (l-1);rw [he] at hh;exact hh
    rw [heq]
    exact Nat.lt_add_of_pos_left (lt_of_lt_of_le (by simp : 0 < x^0)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.sub_pos_of_lt hl.one_lt))))

  have avoidRow {p q t : ℕ} (hq : q.Prime) (ht : 0 < t)
      (hcop : t.Coprime (q * (q-1))) : ¬ q ∣ ∑ j ∈ Finset.range t, p ^ j := by
    let _ : Fact q.Prime := ⟨hq⟩
    intro hd
    have hz : (∑ j ∈ Finset.range t, (p : ZMod q) ^ j) = 0 := by
      have h := (ZMod.natCast_eq_zero_iff (∑ j ∈ Finset.range t, p ^ j) q).mpr hd
      simpa only [Nat.cast_sum, Nat.cast_pow] using h
    have hp : (p : ZMod q) ^ t = 1 := by
      have hh := geom_sum_mul (p : ZMod q) t
      rw [hz, zero_mul] at hh
      exact sub_eq_zero.mp hh.symm
    have hu : (p : ZMod q) ≠ 0 := by
      intro h
      rw [h, zero_pow ht.ne'] at hp
      exact zero_ne_one hp
    have hf := ZMod.pow_card_sub_one_eq_one hu
    have hord : orderOf (p : ZMod q) ∣ Nat.gcd t (q-1) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hp) (orderOf_dvd_of_pow_eq_one hf)
    rw [(Nat.Coprime.of_dvd_right (dvd_mul_left _ _) hcop).gcd_eq_one] at hord
    have hp1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hord)
    rw [hp1] at hz
    have htq : q ∣ t := (ZMod.natCast_eq_zero_iff t q).mp (by simpa using hz)
    exact (hq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_right (dvd_mul_right _ _) hcop).symm) htq

  have avoidSigma {m q : ℕ} (hq : q.Prime) (hm : 0 < m)
      (ht : (σ 0 m).Coprime (q * (q-1))) : ¬ q ∣ σ 1 m := by
    induction m using Nat.recOnPrimeCoprime with
    | zero => omega
    | prime_pow p e hp =>
      rw [sigma_zero_apply_prime_pow hp] at ht
      rw [sigma_one_apply_prime_pow hp]
      exact avoidRow hq (by omega) ht
    | coprime a b ha hb h ia ib =>
      rw [isMultiplicative_sigma.map_mul_of_coprime h] at ht ⊢
      rw [Nat.coprime_mul_iff_left] at ht
      intro hdiv
      exact (hq.dvd_mul.mp hdiv).elim (ia (by omega) ht.1) (ib (by omega) ht.2)

  have crossBound {n l u : ℕ} (hn : 0 < n) (hl : l.Prime) (U : Finset ℕ)
      (hu : U ⊆ n.primeFactors) (hd : ∀ r ∈ U, l ∣ n.factorization r+1)
      (hx : ¬ l ∣ σ 1 n) (hc : σ 1 n ∣ 2*(n*u)) :
      (∏ r ∈ U, r^(n.factorization r)) * (∏ r ∈ U, box n l r) ∣ n*u := by
    obtain ⟨hC,hAC,hodd,_,_⟩ := chunks hn hl U hu hd hx
    refine hAC.mul_dvd_of_dvd_of_dvd ?_ (hodd.dvd_of_dvd_mul_left (hC.trans hc))
    apply dvd_mul_of_dvd_left
    have he := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors,← Finset.prod_sdiff hu] at he
    exact (dvd_mul_left _ _).trans (dvd_of_eq he)

  have groupOdd {n l : ℕ} (hn : 0 < n) (_ho : Odd n) (he : n.Perfect)
      (hl : l.Prime) (hlo : Odd l) (hx : ¬ l ∣ n) (U : Finset ℕ)
      (hu : U ⊆ n.primeFactors) (hd : ∀ r ∈ U, l ∣ n.factorization r+1)
      (hne : U.Nonempty) :
      (∏ r ∈ U, r^(n.factorization r)) *
        (∏ r ∈ U, r^((n.factorization r+1)/l*(l-1))) < n := by
    have hs : σ 1 n = 2*n := by
      rw [sigma_one_apply];exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp he
    have hsn : ¬ l ∣ σ 1 n := by
      rw [hs]
      intro h
      have h2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp ((hl.dvd_mul.mp h).resolve_right hx)
      rw [Nat.odd_iff] at hlo
      omega
    have hh := crossBound (u:=1) hn hl U hu hd hsn (by rw [mul_one,hs])
    rw [mul_one] at hh
    apply lt_of_lt_of_le _ (Nat.le_of_dvd hn hh)
    have h0 (r) (h : r ∈ U) := (Nat.prime_of_mem_primeFactors (hu h)).pos
    have hlt := (chunks hn hl U hu hd hsn).2.2.2.2
    apply Nat.mul_lt_mul_of_pos_left _ (Finset.prod_pos (fun r h => pow_pos (h0 r h) _))
    obtain ⟨q,hq⟩ := hne
    let f := fun r => r^((n.factorization r+1)/l*(l-1))
    change (∏ r ∈ U, f r) < ∏ r ∈ U, box n l r
    rw [← Finset.mul_prod_erase U f hq,← Finset.mul_prod_erase U (box n l) hq]
    have hpos : 0 < ∏ r ∈ U.erase q, f r :=
      Finset.prod_pos (fun r h => pow_pos (h0 r (Finset.mem_erase.mp h).2) _)
    have hle : (∏ r ∈ U.erase q, f r) ≤ ∏ r ∈ U.erase q, box n l r :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun r h => (hlt r (Finset.mem_erase.mp h).2).le)
    exact (Nat.mul_lt_mul_of_pos_right (hlt _ hq) hpos).trans_le (Nat.mul_le_mul_left _ hle)

  have overlap {y q l c : ℕ} (hy : 0 < y) (ht : σ 0 y ∣ l^c)
      (hl : l.Prime) (hq : q.Prime) (hd : q ∣ y) (hs : q ∣ σ 1 y) :
      l ∣ σ 1 y := by
    by_contra hx
    have hneq : l ≠ q := fun h => hx (h.symm ▸ hs)
    have hrow : l ∣ y.factorization q+1 := by
      have hmem := Nat.mem_primeFactors.mpr ⟨hq,hd,hy.ne'⟩
      have h0 : 0 < y.factorization q := (hq.pow_dvd_iff_le_factorization hy.ne' (k:=1)).mp
        (by simpa using hd)
      have hd' : y.factorization q+1 ∣ σ 0 y := by
        rw [sigma_zero_apply,Nat.card_divisors hy.ne']
        exact Finset.dvd_prod_of_mem (fun r => y.factorization r+1) hmem
      obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow hl).mp (hd'.trans ht)
      rw [hb]
      apply dvd_pow_self
      intro hb0
      rw [hb0,pow_zero] at hb
      omega
    have hcong : l ∣ q-1 := by
      by_contra h
      apply avoidSigma hq hy _ hs
      have hc : l.Coprime (q*(q-1)) := Nat.coprime_mul_iff_right.mpr
        ⟨(Nat.coprime_primes hl hq).mpr hneq,hl.coprime_iff_not_dvd.mpr h⟩
      exact Nat.Coprime.of_dvd_left ht (hc.pow_left _)
    have hv := (ZMod.natCast_eq_zero_iff _ _).mpr hcong
    rw [Nat.cast_sub hq.one_lt.le,Nat.cast_one] at hv
    have hv' := sub_eq_zero.mp hv
    have hh := rows (k:=1) hy y.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h)
      (Finset.Subset.refl _)
    simp only [pow_one,mul_one] at hh
    apply hx
    rw [hh]
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun r => σ 1 (r^y.factorization r))
      (Nat.mem_primeFactors.mpr ⟨hq,hd,hy.ne'⟩))
    rw [sigma_one_apply_prime_pow hq,← ZMod.natCast_eq_zero_iff]
    simpa [Nat.cast_sum,hv'] using (ZMod.natCast_eq_zero_iff _ _).mpr hrow

  have commonLength {p b y l c : ℕ} (hp : p.Prime) (hop : Odd p) (hb : Odd b)
      (hy : 0 < y) (hyo : Odd y) (hc : p.Coprime y) (he : (p^b*y).Perfect)
      (hl : l.Prime) (ht : σ 0 y ∣ l^c) : l ∣ p^b*y := by
    obtain ⟨u,ho,hu,h1,h2,_⟩ := strongSpecial hp hop hb hy hyo hc he
    have h3 : u ∣ y := (Nat.coprime_two_left.mpr ho).symm.dvd_of_dvd_mul_left
      (h2 ▸ (dvd_mul_left u (σ 1 (p^b))))
    obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
    have hl' := overlap hy ht hl hq (hq'.trans h3) (h1.symm ▸ dvd_mul_of_dvd_right hq' _)
    rw [h1] at hl'
    exact hl'.trans (Nat.mul_dvd_mul (dvd_refl _) h3)

  have hs : σ 1 n = 2*n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp he
  refine ⟨WallischGap.perfectBound hn hs, ?_, ?_, ?_, ?_⟩
  · exact fun _ hr _ _ hl hd => oddWeight hn ho he hr hl hd
  · exact fun _ hr D hD => oddDistinct hn ho he hr D hD
  · exact fun _ hl hlo hx => groupOdd hn ho he hl hlo hx
  · intro t b y ht hto hb hy hyo hcy eq
    subst n
    exact ⟨strongSpecial ht hto hb hy hyo hcy he,
      fun _ _ hl hd => commonLength ht hto hb hy hyo hcy he hl hd,
      fun _ hj hj1 => specialBound ht hto hb hy hyo hcy he hj hj1⟩

end SpecialPrime

def H1 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n →
    (UniqueFactorizationMonoid.radical n : ℕ) ^ 18 ≤ 2 ^ 51 * n ^ 11

def H2 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n →
    ∃ m p g : ℕ, 0 < m ∧ Odd m ∧ IsSquare m ∧ p.Prime ∧ Odd p ∧
      0 < g ∧ g ∣ m ∧ n = p ^ (m.factorization p + 1) * m ∧
      2 * m = (p ^ (m.factorization p + 1) + 1) * g ∧
      ArithmeticFunction.sigma 1 m = p ^ (m.factorization p + 1) * g

def H3 : Prop :=
  ∀ m p g : ℕ, 0 < m → Odd m → IsSquare m → p.Prime → Odd p →
    0 < g → g ∣ m → 2 * m = (p ^ (m.factorization p + 1) + 1) * g →
    (UniqueFactorizationMonoid.radical (p ^ (m.factorization p + 1) * m) : ℕ) ^ 18 ≤
      2 ^ 51 * (p ^ (m.factorization p + 1) * m) ^ 11 →
    let n := p ^ (m.factorization p + 1) * m
    ((2*n < 2^σ 0 n) ∧
     (∀ r ∈ n.primeFactors, ∀ l i : ℕ, l.Prime → l^(i+1) ∣ n.factorization r+1 →
       r^(l^i*(l-1)) ≤ l*∏ q ∈ (n.primeFactors.erase r).filter
         (fun q => orderOf (r:ZMod q) = l^(i+1)), q^n.factorization q) ∧
     (∀ r ∈ n.primeFactors, ∀ D : Finset ℕ,
       (∀ d ∈ D, d ∣ n.factorization r+1 ∧ ∃ l i : ℕ, l.Prime ∧ d=l^(i+1)) →
         D.card+1 ≤ n.primeFactors.card) ∧
     (∀ l : ℕ, l.Prime → Odd l → ¬ l ∣ n → ∀ U : Finset ℕ, U ⊆ n.primeFactors →
       (∀ r ∈ U, l ∣ n.factorization r+1) → U.Nonempty →
       (∏ r ∈ U, r^(n.factorization r)) *
         (∏ r ∈ U, r^((n.factorization r+1)/l*(l-1))) < n) ∧
     ∀ t b y : ℕ, t.Prime → Odd t → Odd b → 0 < y → Odd y → t.Coprime y → n=t^b*y →
       (∃ u : ℕ, Odd u ∧ 3 ≤ u ∧ σ 1 y = t^b*u ∧ σ 1 (t^b)*u = 2*y ∧ 3*t^b < 2*y) ∧
       (∀ l c : ℕ, l.Prime → σ 0 y ∣ l^c → l ∣ n) ∧
       ∀ j : ℕ, b+1=2*j → 1 < j →
         ∃ u q : ℕ, Odd u ∧ 3 ≤ u ∧ σ 1 y = t^b*u ∧ σ 1 (t^b)*u = 2*y ∧
           q.Prime ∧ Odd q ∧ q ∣ y ∧ q ∣ u ∧ Odd (u.factorization q) ∧
           Odd ((σ 1 (t^(j-1))).factorization q) ∧ ¬q ∣ (t^j+1)/2 ∧
           ((q ∣ j ∧ q ∣ t-1) ∨ 2*j.minFac+1 ≤ q) ∧
           j.minFac ≤ q ∧ j.minFac*t^b < 2*y ∧
           (j.Coprime (t-1) → (2*j.minFac+1)*t^b < 2*y)) →
    ArithmeticFunction.sigma 1 m ≠ p ^ (m.factorization p + 1) * g

theorem main : H1 → H2 → H3 → type_of% @PerfectNumbers.odd_perfect_number_conjecture := by
  intro bound splitSquare excludeGap n hn
  by_contra h
  have ho : Odd n := Nat.not_even_iff_odd.mp h
  obtain ⟨m, p, g, hm, hom, hs, hp, hop, hg, hd, he, hgap, hsum⟩ := splitSquare n hn ho
  have hr := bound n hn ho
  have hx := SpecialPrime.necessary ho.pos ho hn
  rw [he] at hr hx
  exact excludeGap m p g hm hom hs hp hop hg hd hgap hr hx hsum

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R3
