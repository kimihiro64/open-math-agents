import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R3
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @kimihiro64
-- Adapted from our Robin1984 note on odd perfect numbers.
-- This is the elementary radical estimate with exponent 11/18.

open UniqueFactorizationMonoid

namespace Robin1984.OddPerfect

theorem noSquareEulerReturn {p r z : Nat} (hp : 3 <= p) (hpp : p.Prime)
    (hr : r % 2 = 1) (hz : z % 2 = 1)
    (hpr : Dvd.dvd r (p*p+p+1)) (hrz : Dvd.dvd z (r*r+r+1)) :
    Not (Dvd.dvd (p*p) (z+1)) := by
  intro hzp
  cases hpr
  rename_i h hh
  cases hrz
  rename_i m hm
  cases hzp
  rename_i c hc
  have hop : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with htwo | hodd
    . omega
    . exact hodd
  have hop2 : p*p % 2 = 1 := by rw [Nat.mul_mod, hop]
  have hoh : h % 2 = 1 := by
    have ht : (p*p+p+1) % 2 = 1 := by
      rw [Nat.add_mod, Nat.add_mod (p*p) p, hop2, hop]
    rw [hh, Nat.mul_mod, hr, one_mul, Nat.mod_mod] at ht
    exact ht
  have hoc : c % 2 = 0 := by
    have ht : (z+1) % 2 = 0 := by omega
    rw [hc, Nat.mul_mod, hop2, one_mul, Nat.mod_mod] at ht
    exact ht
  have hc2 : 2 <= c := by
    by_contra hc0
    have hzero : c = 0 := by omega
    rw [hzero, Nat.mul_zero] at hc
    omega
  have hm1 : 1 <= m := by
    by_contra hm0
    have hzero : m = 0 := by omega
    rw [hzero, Nat.mul_zero] at hm
    omega
  have hppos : 0 < p*p := by positivity
  have hrp : p + 2 <= r := by
    suffices p < r by omega
    by_contra! h
    have ha := Nat.mul_le_mul h h
    have hb := Nat.mul_le_mul_left (p*p) hc2
    have hd := Nat.mul_le_mul_left z hm1
    have he := Nat.mul_le_mul hp (show 1 <= p by omega)
    nlinarith only [ha, hb, hd, he, h, hp, hm, hc]
  have hhmax : h + 2 <= p := by
    suffices h < p by omega
    by_contra! hge
    have ht := Nat.mul_le_mul hrp hge
    nlinarith only [ht, hh, hp]
  have heq : p*p*(c*m*h*h) =
      p*p*(p*p+2*p+3+h) + (2*p+1+(p+1)*h+(m+1)*h*h) := by
    calc
      _ = (p*p*c)*m*h*h := by ring
      _ = (z*m + m)*h*h := by rw [<- hc]; ring
      _ = (r*h)*(r*h) + h*(r*h) + (m+1)*h*h := by rw [<- hm]; ring
      _ = _ := by rw [<- hh]; ring
  have hle : p*p+2*p+3+h <= c*m*h*h := by
    apply Nat.le_of_mul_le_mul_right _ hppos
    rw [Nat.mul_comm _ (p*p), Nat.mul_comm (c*m*h*h) (p*p)]
    omega
  cases Nat.exists_eq_add_of_le hle
  rename_i k hk
  have hkp : p*p*k = 2*p+1+(p+1)*h+(m+1)*h*h := by
    rw [hk, Nat.mul_add] at heq
    exact Nat.add_left_cancel heq
  have hok : k % 2 = 1 := by
    have ht : c*m*h*h % 2 = 0 := by
      rw [Nat.mul_mod, Nat.mul_mod (c*m) h, Nat.mul_mod c m, hoc]
      simp
    omega
  have hk1 : k = 1 := by
    by_contra hkne
    cases Nat.exists_eq_add_of_le (show 3 <= k by omega)
    rename_i w hw
    subst k
    have hm2 := Nat.mul_le_mul_right h (Nat.mul_le_mul_right h
      (Nat.mul_le_mul_right m hc2))
    have hhs := Nat.mul_le_mul hhmax hhmax
    have hph := Nat.mul_le_mul_left p hhmax
    have hwp := Nat.mul_le_mul_right w hppos
    have hp3 := Nat.mul_le_mul hp hp
    nlinarith only [hkp, hk, hm2, hhs, hph, hhmax, hwp, hp3, hp]
  subst k
  have hd : Dvd.dvd h (p+3) := by
    apply (Nat.dvd_add_iff_right
      (Nat.dvd_add (Nat.dvd_mul_left h r) (dvd_refl h))).mpr
    have hsum : r*h+h+(p+3) = c*m*h*h := by omega
    rw [hsum]
    exact Nat.dvd_mul_left _ _
  have h7 : Dvd.dvd h 7 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hd p)).mpr
    have hsum : p*(p+3)+7 = (p*p+p+1) + 2*(p+3) := by ring
    rw [hsum, hh]
    exact Nat.dvd_add (Nat.dvd_mul_left _ _) (dvd_mul_of_dvd_right hd 2)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp h7 with hone | hseven
  . subst h
    simp only [Nat.mul_one] at hkp hk
    have hp9 : p <= 9 := by
      by_contra! hbig
      have hsq := Nat.mul_le_mul_right p hbig
      nlinarith only [hsq, hbig, Nat.mul_le_mul_right m hc2, hkp, hk]
    have hcases : Or (p = 3) (Or (p = 5) (Or (p = 7) (p = 9))) := by omega
    rcases hcases with h3 | h5 | h7 | h9
    . subst p
      clear * - hkp hm1
      omega
    . subst p
      have hm7 : m = 7 := by
        clear * - hkp
        omega
      rw [hm7] at hk
      clear * - hk
      omega
    . subst p
      have hm25 : m = 25 := by
        clear * - hkp
        omega
      rw [hm25] at hk
      clear * - hk
      omega
    . subst p
      exact (by decide : Not (Nat.Prime 9)) hpp
  . subst h
    have hlo : 13 < p := by
      by_contra! hsmall
      have hsq := Nat.mul_le_mul_right p hsmall
      nlinarith only [hsq, hsmall, hkp, hm1]
    have hhi : p <= 25 := by
      by_contra! hbig
      have hsq := Nat.mul_le_mul_right p hbig
      nlinarith only [hsq, hbig, Nat.mul_le_mul_right m hc2, hkp, hk]
    have he : p = 25 := by
      clear * - hop hd hlo hhi
      omega
    subst p
    exact (by decide : Not (Nat.Prime 25)) hpp

theorem oddGeomParity {r : Nat} (hr : r % 2 = 1) (a : Nat) :
    (Finset.sum (Finset.range a) (fun i => r^i)) % 2 = a % 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hr, one_pow]
    exact (Nat.add_mod a 1 2).symm

theorem supplierPairOrDouble {r : Nat} (hr : r.Prime)
    (S : Finset Nat) (F : Nat -> Nat) (h : Dvd.dvd (r^2) (S.prod F)) :
    Or (Exists fun q => And (Membership.mem S q) (Dvd.dvd (r^2) (F q)))
      (Exists fun q => Exists fun s =>
        And (Membership.mem S q) (And (Membership.mem S s)
          (And (Not (q = s)) (And (Dvd.dvd r (F q)) (Dvd.dvd r (F s)))))) := by
  have hex : forall T : Finset Nat, Dvd.dvd r (T.prod F) ->
      Exists fun s => And (Membership.mem T s) (Dvd.dvd r (F s)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro hd
      rw [Finset.prod_empty] at hd
      have hl := Nat.le_of_dvd Nat.one_pos hd
      have hgt := hr.one_lt
      omega
    | @insert q T hq ih =>
      intro hd
      rw [Finset.prod_insert hq] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      . exact Exists.intro q (And.intro (Finset.mem_insert_self _ _) h1)
      . cases ih h2
        rename_i s hs
        exact Exists.intro s (And.intro (Finset.mem_insert_of_mem hs.1) hs.2)
  have hrS := dvd_trans (dvd_pow_self r (by decide : Not (2 = (0 : Nat)))) h
  cases hex S hrS
  rename_i q hq
  by_cases hq2 : Dvd.dvd (r^2) (F q)
  . exact Or.inl (Exists.intro q (And.intro hq.1 hq2))
  right
  have htail : Dvd.dvd r ((S.erase q).prod F) := by
    by_contra hno
    have hcop := (hr.coprime_iff_not_dvd.mpr hno).pow_left 2
    have hmain : Dvd.dvd (r^2) (F q * (S.erase q).prod F) := by
      rw [Finset.mul_prod_erase _ _ hq.1]
      exact h
    exact hq2 (hcop.dvd_of_dvd_mul_right hmain)
  cases hex _ htail
  rename_i s hs
  have hmem := Finset.mem_erase.mp hs.1
  exact Exists.intro q (Exists.intro s (And.intro hq.1
    (And.intro hmem.2 (And.intro (Ne.symm hmem.1) (And.intro hq.2 hs.2)))))

theorem geometricCost {q : Nat} (hq : q.Prime) (b : Nat) :
    let F := Finset.sum (Finset.range (b+1)) (fun i => q^i)
    And (q^b <= F) (And (F <= 2*q^b) (F*(q-1)+1 = q^(b+1))) := by
  intro F
  have h2 := hq.two_le
  have hg : F*(q-1)+1 = q^(b+1) := by
    have h := geom_sum_mul_add (q-1) (b+1)
    rw [Nat.sub_add_cancel (show 1 <= q from hq.pos)] at h
    exact h
  refine And.intro ?_ (And.intro ?_ hg)
  . unfold F
    rw [Finset.sum_range_succ]
    exact Nat.le_add_left _ _
  . apply Nat.le_of_mul_le_mul_right _ (show 0 < q-1 by omega)
    calc
      F*(q-1) <= q^(b+1) := by omega
      _ = q*q^b := pow_succ' q b
      _ <= (2*(q-1))*q^b := Nat.mul_le_mul_right _ (by omega)
      _ = 2*q^b*(q-1) := by ring

theorem radicalDoubleSupply {q p r m h : Nat} (hq : 3 <= q)
    (hm : 0 < m) (hh : 0 < h) (hr : 3 <= r)
    (hp : m*p = r^2+r+1) (he : h*r^2 = q^2+q+1)
    (hd : Dvd.dvd q (p+1)) : p^2 <= 81*q^3 := by
  let k := 1+(m+1)*h
  have hk : Dvd.dvd q (h*r+k) := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_left q (q+1))).mpr
    have ht : (q+1)*q+(h*r+k) = h*m*(p+1) := by
      calc
        _ = h*r^2+h*r+(m+1)*h := by unfold k; nlinarith only [he]
        _ = h*(m*p)+h*m := by rw [hp]; ring
        _ = _ := by ring
    rw [ht]
    exact dvd_mul_of_dvd_right hd _
  have hs : Nat.ModEq q (k^2) ((h*r)^2) := by
    have hz := Nat.modEq_zero_iff_dvd.mpr hk
    have h1 := hz.mul_left k
    have h2 := hz.mul_right (h*r)
    rw [Nat.mul_add, Nat.mul_zero] at h1
    rw [Nat.add_mul, Nat.zero_mul, Nat.add_comm] at h2
    rw [pow_two k, pow_two (h*r)]
    exact Nat.ModEq.add_left_cancel' (k*(h*r)) (h1.trans h2.symm)
  have hq0 : 0 < q := by omega
  have hmh := Nat.le_mul_of_pos_left h hm
  have h1 : 0 < k^2-h := by
    have hl : h < k := by unfold k; rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.sub_pos_of_lt (lt_of_lt_of_le hl (Nat.le_self_pow (by decide : Not ((2 : Nat) = 0)) k))
  have hdv : Dvd.dvd q (k^2-h) := by
    have h2 : Nat.ModEq q ((h*r)^2) h := by
      rw [show (h*r)^2 = h*(h*r^2) by ring, he, Nat.mul_add, Nat.mul_one,
        show q^2+q = (q+1)*q by ring, Nat.add_comm]
      exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right (Nat.dvd_mul_left q _) h)
    have heq := hs.trans h2
    have h3 : h+(k^2-h) = k^2 := by omega
    apply Nat.add_modEq_left_iff.mp
    rwa [h3]
  have hsize : q <= (3*m*h)^2 := by
    have hk3 : k <= 3*m*h := by
      unfold k
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    exact le_trans (le_trans (Nat.le_of_dvd h1 hdv) (Nat.sub_le _ _))
      (Nat.pow_le_pow_left hk3 2)
  have hpr : m*p <= 2*r^2 := by
    nlinarith only [hp, hr, Nat.mul_le_mul_right r hr]
  have hv : p*(3*m*h) <= 9*q^2 := by
    calc
      p*(3*m*h) = 3*h*(m*p) := by ring
      _ <= 3*h*(2*r^2) := Nat.mul_le_mul_left _ hpr
      _ = 6*(h*r^2) := by ring
      _ <= 9*q^2 := by nlinarith only [he, hq, Nat.mul_le_mul_right q hq]
  apply Nat.le_of_mul_le_mul_left _ hq0
  calc
    q*p^2 <= (3*m*h)^2*p^2 := Nat.mul_le_mul_right _ hsize
    _ = (p*(3*m*h))^2 := by ring
    _ <= (9*q^2)^2 := Nat.pow_le_pow_left hv _
    _ = q*(81*q^3) := by ring

theorem oddRadicalNoReturn {r p m : Nat} (hr : 3 <= r) (hor : r % 2 = 1)
    (hop : p % 2 = 1) (he : m*p = r^2+r+1) :
    Not (Dvd.dvd r (p+1)) := by
  intro hd
  have hmo : m % 2 = 1 := by
    have h := congrArg (fun t => t % 2) he
    change m*p % 2 = (r^2+r+1) % 2 at h
    rw [Nat.mul_mod m p, hop, Nat.mul_one, pow_two r, Nat.add_mod (r*r+r) 1,
      Nat.add_mod (r*r) r, Nat.mul_mod r r, hor] at h
    omega
  have hmd : Dvd.dvd r (m+1) := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_left r (r+1))).mpr
    rw [show (r+1)*r+(m+1) = m*(p+1) by nlinarith only [he]]
    exact dvd_mul_of_dvd_right hd _
  have hmin : forall x : Nat, x % 2 = 1 -> Dvd.dvd r (x+1) -> 2*r <= x+1 := by
    intro x hx hd'
    cases hd'
    rename_i d hd'
    have h2 : 2 <= d := by
      by_contra! hf
      rcases (show Or (d = 0) (d = 1) by omega) with h | h
      . rw [h, Nat.mul_zero] at hd'
        omega
      . rw [h, Nat.mul_one] at hd'
        omega
    rw [hd', Nat.mul_comm r]
    exact Nat.mul_le_mul_right _ h2
  have hp := hmin p hop hd
  have hm1 := hmin m hmo hmd
  have h7 : (2*r-1)*(2*r-1) <= m*p := Nat.mul_le_mul (by omega) (by omega)
  have h8 : 2*r-1+1 = 2*r := by omega
  nlinarith only [h7, he, h8, congrArg (fun a => a^2) h8, Nat.mul_le_mul_right r hr, hr]

theorem oddRadicalF {q : Nat} : Nat.Coprime q (q^2+q+1) := by
  rw [show q^2+q+1 = q*(q+1)+1 by ring]
  exact Nat.Coprime.of_dvd_left (Nat.dvd_mul_right q (q+1))
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))

theorem oddRadicalExcess {B : Nat} (hB : 0 < B)
    (hall : forall q, Membership.mem B.primeFactors q -> 2 <= B.factorization q) :
    And ((radical B : Nat)^2 <= B) (forall q, Membership.mem B.primeFactors q ->
      (radical B : Nat)^2*q^(B.factorization q-2) <= B) := by
  have hD : (radical B : Nat)^2 = B.primeFactors.prod (fun s => s^2) := by
    rw [Nat.radical_eq_prod_primeFactors, <- Finset.prod_pow]
  have hN := Nat.prod_primeFactors_pow_factorization hB.ne'
  have hle : forall s, Membership.mem B.primeFactors s -> s^2 <= s^B.factorization s :=
    fun s hs => Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors hs) (hall s hs)
  constructor
  . rw [hD]
    exact le_trans (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hle) hN.ge
  . intro q hq
    rw [hD, <- Finset.prod_erase_mul _ _ hq, Nat.mul_assoc, <- pow_add,
      Nat.add_sub_of_le (hall q hq)]
    rw [<- Finset.prod_erase_mul _ _ hq] at hN
    exact le_trans (Nat.mul_le_mul_right _
      (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun s hs => hle s (Finset.mem_of_mem_erase hs)))) hN.ge

theorem perfectCutBoundary {n : Nat} (hn : Nat.Perfect n) (T : Finset Nat)
    (hsub : forall p, Membership.mem T p -> Membership.mem n.primeFactors p)
    (hT : T.Nonempty) (hA : (n.primeFactors \ T).Nonempty) :
    Exists fun q => Exists fun p => And (Membership.mem T q)
      (And (Membership.mem (n.primeFactors \ T) p)
        (Dvd.dvd p (Finset.sum (Finset.range (n.factorization q+1)) (fun j => q^j)))) := by
  let A := n.primeFactors \ T
  let F := fun p : Nat => Finset.sum (Finset.range (n.factorization p+1)) (fun j => p^j)
  let E := fun p : Nat => p^n.factorization p
  have hmem : forall p, Membership.mem A p -> Membership.mem n.primeFactors p :=
    fun p hp => (Finset.mem_sdiff.mp hp).1
  have hpos : forall p, Membership.mem n.primeFactors p -> 0 < E p :=
    fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _
  have hlt : forall p, Membership.mem n.primeFactors p -> E p < F p := by
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    have hb := h.1.factorization_pos_of_dvd hn.2.ne' h.2.1
    have h1 : 0 < Finset.sum (Finset.range (n.factorization p)) (fun j => p^j) :=
      Finset.sum_pos (fun j _ => pow_pos h.1.pos _) (Exists.intro 0 (Finset.mem_range.mpr hb))
    unfold E F
    rw [Finset.sum_range_succ]
    omega
  have hfull := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  rw [Nat.sum_divisors hn.2.ne'] at hfull
  have heq : A.prod F * T.prod F = 2*(A.prod E * T.prod E) := by
    unfold A
    rw [Finset.prod_sdiff hsub, Finset.prod_sdiff hsub]
    have h : n.primeFactors.prod E = n := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
    rw [h]
    exact hfull
  have hstrict : forall S : Finset Nat, S.Nonempty ->
      (forall p, Membership.mem S p -> Membership.mem n.primeFactors p) ->
      S.prod E < S.prod F := by
    intro S hs ht
    cases hs
    rename_i q hq
    have hu : (S.erase q).prod E <= (S.erase q).prod F :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hlt p (ht p (Finset.mem_of_mem_erase hp))).le)
    have hv : 0 < (S.erase q).prod E :=
      Finset.prod_pos (fun p hp => hpos p (ht p (Finset.mem_of_mem_erase hp)))
    rw [<- Finset.prod_erase_mul S E hq, <- Finset.prod_erase_mul S F hq]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (hlt q (ht q hq)) hv)
      (Nat.mul_le_mul_right _ hu)
  have ha : A.prod E < A.prod F := hstrict A hA hmem
  have hb := hstrict T hT hsub
  by_contra hno
  have hcop : Nat.Coprime (A.prod E) (T.prod F) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply Nat.Coprime.pow_left
    apply (Nat.prime_of_mem_primeFactors (hmem p hp)).coprime_iff_not_dvd.mpr
    intro hd
    exact hno (Exists.intro q (Exists.intro p (And.intro hq (And.intro hp hd))))
  have hd : Dvd.dvd (A.prod E) (A.prod F * T.prod F) := by
    rw [heq]
    exact dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _
  cases hcop.dvd_of_dvd_mul_right hd
  rename_i d hd
  have hd2 : 2 <= d := by
    by_contra! h
    have hle := Nat.mul_le_mul_left (A.prod E) (show d <= 1 by omega)
    rw [Nat.mul_one] at hle
    omega
  have hf : 2*A.prod E <= A.prod F := by
    rw [hd, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hd2
  have h0 : 0 < A.prod E := Finset.prod_pos (fun p hp => hpos p (hmem p hp))
  have hx := Nat.mul_lt_mul_of_pos_left hb (show 0 < 2*A.prod E by omega)
  have hy := Nat.mul_le_mul_right (T.prod F) hf
  rw [heq, <- Nat.mul_assoc] at hy
  exact (not_le_of_gt hx) hy

theorem oddPerfectCutHeight {n : Nat} (hn : Nat.Perfect n) (ho : Odd n)
    (s : Real) (hs : 0 < s) (T : Finset Nat)
    (hsub : forall q, Membership.mem T q -> Membership.mem n.primeFactors q)
    (hA : (n.primeFactors \ T).Nonempty)
    (hb : forall q, Membership.mem T q -> 2 <= n.factorization q)
    (x : Nat) (hx : forall p, Membership.mem (n.primeFactors \ T) p -> x <= p) :
    let F := fun q : Nat => Finset.sum (Finset.range (n.factorization q+1)) (fun j => q^j)
    ((3 : Real)^s-1)*T.sum (fun q => ((x : Real)/(q : Real))^s) <=
      (3 : Real)^s*(T.prod (fun q => ((F q : Real)/(q : Real))^s)-1) := by
  intro F
  let C := fun q : Nat => (F q : Real)/(q : Real)
  let D := fun q => (C q)^s
  let c := (3 : Real)^s
  have hc : 1 <= c := Real.one_le_rpow (by norm_num) hs.le
  change (c-1)*T.sum (fun q => ((x : Real)/(q : Real))^s) <= c*(T.prod D-1)
  induction T using Finset.strongInductionOn generalizing x with
  | _ T ih =>
    by_cases ht : T.Nonempty
    . cases perfectCutBoundary hn T hsub ht hA
      rename_i q h
      cases h
      rename_i p h
      have hq := h.1
      have hp := h.2.1
      have hd : Dvd.dvd p (F q) := h.2.2
      have hq' := Nat.mem_primeFactors.mp (hsub q hq)
      have hq3 : 3 <= q := by
        have hq2 := hq'.1.two_le
        by_contra! h2
        have hz : Dvd.dvd 2 n := by rw [<- show q = 2 by omega]; exact hq'.2.1
        have hv := Nat.dvd_iff_mod_eq_zero.mp hz
        have hu := Nat.odd_iff.mp ho
        omega
      have hq0 : 0 < (q : Real) := Nat.cast_pos.mpr hq'.1.pos
      have hF : q^2 <= F q := by
        apply le_trans (Nat.pow_le_pow_right hq'.1.pos (hb q hq))
        unfold F
        rw [Finset.sum_range_succ]
        exact Nat.le_add_left _ _
      have h3 : 3 <= C q := by
        unfold C
        field_simp
        have hle : 3*q <= F q := by
          rw [pow_two] at hF
          exact le_trans (Nat.mul_le_mul_right q hq3) hF
        exact_mod_cast hle
      have hCp : 0 <= C q := by linarith only [h3]
      have hD : c <= D q := Real.rpow_le_rpow (by norm_num) h3 hs.le
      have hX : (x : Real)/(q : Real) <= C q := by
        have hfp := lt_of_lt_of_le (pow_pos hq'.1.pos 2) hF
        have hh := le_trans (hx p hp) (Nat.le_of_dvd hfp hd)
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) hq0.le
      have hqprice : ((x : Real)/(q : Real))^s <= D q :=
        Real.rpow_le_rpow (by positivity) hX hs.le
      let y := min x q
      have hy : (x : Real) <= C q * (y : Real) := by
        rcases le_total x q with h | h
        . have he : y = x := min_eq_left h
          rw [he]
          exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [h3])
        . have he : y = q := min_eq_right h
          rw [he]
          field_simp at hX
          rwa [mul_comm]
      have hA' : (n.primeFactors \ T.erase q).Nonempty :=
        Exists.intro q (Finset.mem_sdiff.mpr (And.intro (hsub q hq) (Finset.notMem_erase _ _)))
      have hlow : forall r, Membership.mem (n.primeFactors \ T.erase q) r -> y <= r := by
        intro r hr
        have hu := Finset.mem_sdiff.mp hr
        by_cases he : r = q
        . rw [he]
          exact min_le_right _ _
        have hv : Not (Membership.mem T r) :=
          fun hrt => hu.2 (Finset.mem_erase.mpr (And.intro he hrt))
        exact le_trans (min_le_left _ _) (hx r (Finset.mem_sdiff.mpr (And.intro hu.1 hv)))
      have hind := ih (T.erase q) (Finset.erase_ssubset hq)
        (fun r hr => hsub r (Finset.mem_of_mem_erase hr)) hA'
        (fun r hr => hb r (Finset.mem_of_mem_erase hr)) y hlow
      let S := T.erase q
      let f := fun a r : Nat => ((a : Real)/(r : Real))^s
      have htail : S.sum (f x) <= D q*S.sum (f y) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro r _
        unfold D
        rw [<- Real.mul_rpow hCp (by positivity), <- mul_div_assoc]
        exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right hy (Nat.cast_nonneg _)) hs.le
      change (c-1)*S.sum (f y) <= c*(S.prod D-1) at hind
      change (c-1)*T.sum (f x) <= c*(T.prod D-1)
      rw [<- Finset.sum_erase_add T (f x) hq, <- Finset.prod_erase_mul T D hq]
      change (c-1)*(S.sum (f x) + f x q) <= c*(S.prod D*D q-1)
      change f x q <= D q at hqprice
      have hD0 : 0 <= D q := le_trans (le_trans zero_le_one hc) hD
      linarith only [mul_le_mul_of_nonneg_left hind hD0, hD,
        mul_le_mul_of_nonneg_left hqprice (sub_nonneg.mpr hc),
        mul_le_mul_of_nonneg_left htail (sub_nonneg.mpr hc)]
    . rw [show T = ({} : Finset Nat) from not_not.mp
        (fun h => ht (Finset.nonempty_iff_ne_empty.mpr h))]
      simp only [Finset.sum_empty, Finset.prod_empty, sub_self, mul_zero, le_refl]

theorem perfectCutDeficit {n : Nat} (hn : Nat.Perfect n) :
    1 <= 2*n.primeFactors.sum (fun q => 1/(q : Real)) := by
  let F := fun q : Nat => Finset.sum (Finset.range (n.factorization q+1)) (fun j => q^j)
  let E := fun q : Nat => q^n.factorization q
  let d := fun q => (E q : Real)/(F q : Real)
  let w := fun q : Nat => 1/(q : Real)
  have hrow : forall q, Membership.mem n.primeFactors q ->
      And (0 <= d q) (And (d q <= 1) (1 <= w q + d q)) := by
    intro q hq
    have hq0 := Nat.pos_of_mem_primeFactors hq
    have he : E q <= F q := by
      unfold F
      rw [Finset.sum_range_succ]
      exact Nat.le_add_left _ _
    have hf : 0 < F q := lt_of_lt_of_le (pow_pos hq0 _) he
    have hE : 0 < E q := pow_pos hq0 _
    have hq1 : 1 <= q := hq0
    have hg := geom_sum_mul_add (q-1) (n.factorization q+1)
    rw [Nat.sub_add_cancel hq1, pow_succ] at hg
    change F q*(q-1)+1 = E q*q at hg
    have hle : q*F q <= F q+q*E q := by
      have he1 : F q*(q-1)+F q = F q*q := by
        rw [<- Nat.mul_succ, show (q-1).succ = q by omega]
      rw [Nat.mul_comm q, Nat.mul_comm q]
      omega
    unfold d w
    refine And.intro (by positivity) (And.intro ?_ ?_)
    . field_simp
      exact_mod_cast he
    . have hx : (q : Real)*(F q : Real) <= (F q : Real)+(q : Real)*(E q : Real) := by
        exact_mod_cast hle
      field_simp
      linarith only [hx]
  have aux : forall S : Finset Nat,
      (forall q, Membership.mem S q -> Membership.mem n.primeFactors q) ->
      And (S.prod d <= 1) (1 <= S.sum w + S.prod d) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert q S hq ih =>
      intro hsub
      have hh := ih (fun r hr => hsub r (Finset.mem_insert_of_mem hr))
      have h := hrow q (hsub q (Finset.mem_insert_self _ _))
      rw [Finset.sum_insert hq, Finset.prod_insert hq]
      constructor
      . exact le_trans (mul_le_of_le_one_right h.1 hh.1) h.2.1
      . linarith only [h.2.2, hh.2,
          mul_nonneg (sub_nonneg.mpr h.2.1) (sub_nonneg.mpr hh.1)]
  have h1 := (aux n.primeFactors (fun _ h => h)).2
  have ht : n.primeFactors.prod F = 2*n := by
    have h := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
    rw [Nat.sum_divisors hn.2.ne'] at h
    exact h
  have hden : n.primeFactors.prod E = n := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have h2 : n.primeFactors.prod d = 1/2 := by
    unfold d
    rw [Finset.prod_div_distrib, <- Nat.cast_prod, <- Nat.cast_prod, ht, hden,
      Nat.cast_mul, Nat.cast_ofNat]
    have hn0 := hn.2
    field_simp
  rw [h2] at h1
  unfold w at h1
  linarith only [h1]

theorem perfectPrimeCutGap {n : Nat} (hn : Nat.Perfect n) (ho : Odd n)
    (T : Finset Nat)
    (hsub : forall q, Membership.mem T q -> Membership.mem n.primeFactors q)
    (hA : (n.primeFactors \ T).Nonempty)
    (hb : forall q, Membership.mem T q -> 2 <= n.factorization q)
    (x : Nat) (hx : forall p, Membership.mem (n.primeFactors \ T) p -> x <= p) :
    x+3 <= 2*(n.primeFactors \ T).card + 6*T.prod (fun q => q^(n.factorization q-1)) := by
  let A := n.primeFactors \ T
  let F := fun q : Nat => Finset.sum (Finset.range (n.factorization q+1)) (fun j => q^j)
  let E := fun q : Nat => q^n.factorization q
  let V := fun q : Nat => q^(n.factorization q-1)
  let w := fun q : Nat => (x : Real)/(q : Real)
  have hmass : (x : Real) <= 2*(A.sum w + T.sum w) := by
    unfold A w
    rw [Finset.sum_sdiff hsub]
    have h := mul_le_mul_of_nonneg_left (perfectCutDeficit hn) (Nat.cast_nonneg x : (0 : Real) <= x)
    rw [mul_one, mul_left_comm, Finset.mul_sum] at h
    simp only [mul_one_div] at h
    exact h
  have hsmall : A.sum w <= (A.card : Real) := by
    have h : A.sum w <= A.sum (fun _ => (1 : Real)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp0 := Nat.pos_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
      field_simp
      exact_mod_cast hx p hp
    simpa using h
  have hpos : 0 < A.prod E :=
    Finset.prod_pos (fun p hp => pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1) _)
  have he : A.prod E <= A.prod F := by
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q _
    rw [Finset.sum_range_succ]
    exact Nat.le_add_left _ _
  have hT : T.prod F <= 2*T.prod E := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    apply le_trans (Nat.mul_le_mul_right _ he)
    have ht := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
    rw [Nat.sum_divisors hn.2.ne'] at ht
    have hh : n.primeFactors.prod F = 2*n := ht
    have heq : n.primeFactors.prod E = n :=
      (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
    unfold A
    rw [Finset.prod_sdiff hsub, Nat.mul_left_comm, Finset.prod_sdiff hsub, heq, hh]
  have hid : T.prod E = (T.prod id)*(T.prod V) := by
    rw [<- Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    have hh := hb q hq
    change q^n.factorization q = q*q^(n.factorization q-1)
    rw [<- pow_succ', Nat.sub_add_cancel (show 1 <= n.factorization q by omega)]
  have hsum := oddPerfectCutHeight hn ho 1 zero_lt_one T hsub hA hb x hx
  change ((3 : Real)^(1 : Real)-1)*T.sum (fun q => (w q)^(1 : Real)) <=
    (3 : Real)^(1 : Real)*(T.prod (fun q => ((F q : Real)/(q : Real))^(1 : Real))-1) at hsum
  simp only [Real.rpow_one] at hsum
  have hratio : T.prod (fun q => (F q : Real)/(q : Real)) <= 2*((T.prod V : Nat) : Real) := by
    have hpos' : 0 < T.prod id := Finset.prod_pos (fun p hp => Nat.pos_of_mem_primeFactors (hsub p hp))
    have hh : T.prod F <= 2*(T.prod id*T.prod V) := by rwa [<- hid]
    change T.prod (fun q => (F q : Real)/((id q : Nat) : Real)) <= _
    rw [Finset.prod_div_distrib, <- Nat.cast_prod, <- Nat.cast_prod]
    have ht : ((T.prod F : Nat) : Real) <=
        2*(((T.prod id : Nat) : Real)*((T.prod V : Nat) : Real)) := by exact_mod_cast hh
    field_simp
    linarith only [ht]
  have hresult : (x : Real)+3 <= 2*(A.card : Real)+6*((T.prod V : Nat) : Real) := by
    linarith only [hmass, hsmall, hsum, hratio]
  exact_mod_cast hresult

theorem oddRadicalWeightedCut {n p : Nat} (hn : Nat.Perfect n) (ho : Odd n)
    (hp : Membership.mem n.primeFactors p)
    (hb : forall q, Membership.mem (n.primeFactors.erase p) q -> 2 <= n.factorization q) :
    let J := n.primeFactors.erase p
    let C := fun q => (11*(n.factorization q : Real)-18)*Real.log (q : Real)
    forall (B : Finset Nat) (Y : Real), (forall q, Membership.mem B q -> Membership.mem J q) ->
      B.card <= 4 -> Y <= Real.log (p : Real) ->
      (forall q, Membership.mem B q -> Y <= Real.log (q : Real)) ->
      B.sum C + 4*Y <= J.sum C + 16*Real.log 2 := by
  intro J C B Y hsub hcard hY hmin
  let T := J \ B
  let A := n.primeFactors \ T
  have hT : forall q, Membership.mem T q -> Membership.mem J q :=
    fun q hq => (Finset.mem_sdiff.mp hq).1
  have ha : A = insert p B := by
    ext q
    rw [Finset.mem_insert, Finset.mem_sdiff]
    constructor
    . intro hq
      by_cases h : q = p
      . exact Or.inl h
      . right
        by_contra he
        exact hq.2 (Finset.mem_sdiff.mpr (And.intro
          (Finset.mem_erase.mpr (And.intro h hq.1)) he))
    . intro hq
      rcases hq with h | h
      . subst q
        exact And.intro hp (fun he => (Finset.mem_erase.mp (hT p he)).1 rfl)
      . exact And.intro (Finset.mem_of_mem_erase (hsub q h))
          (fun he => (Finset.mem_sdiff.mp he).2 h)
  have hA : A.Nonempty := Exists.intro p (by rw [ha]; exact Finset.mem_insert_self _ _)
  let x := A.min' hA
  have hxm : Membership.mem A x := A.min'_mem hA
  have hx0 := Nat.pos_of_mem_primeFactors (Finset.mem_sdiff.mp hxm).1
  have hx : Y <= Real.log (x : Real) := by
    rw [ha] at hxm
    rcases Finset.mem_insert.mp hxm with he | he
    . rw [he]
      exact hY
    . exact hmin x he
  let V := fun q => q^(n.factorization q-1)
  have hgt : forall q, Membership.mem T q -> Membership.mem n.primeFactors q :=
    fun q hq => Finset.mem_of_mem_erase (hT q hq)
  have hV : forall q, Membership.mem T q -> 0 < V q :=
    fun q hq => pow_pos (Nat.pos_of_mem_primeFactors (hgt q hq)) _
  have hv : 0 < T.prod V := Finset.prod_pos hV
  have hn1 : A.card <= 5 := by
    rw [ha]
    exact le_trans (Finset.card_insert_le _ _) (by omega)
  have hle : x+3 <= 2*A.card+6*T.prod V :=
    perfectPrimeCutGap hn ho T hgt hA (fun q hq => hb q (hT q hq)) x
      (fun q hq => Finset.min'_le A q hq)
  have hxv : x <= 2^4*T.prod V := by omega
  have hh := Real.log_le_log (Nat.cast_pos.mpr hx0) (Nat.cast_le.mpr hxv)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Nat.cast_ofNat, Nat.cast_prod,
    Real.log_prod (fun q hq => (Nat.cast_pos.mpr (hV q hq)).ne')] at hh
  have hsum : 4*T.sum (fun q => Real.log (V q : Real)) <= T.sum C := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have h := hb q (hT q hq)
    change 4*Real.log ((q^(n.factorization q-1) : Nat) : Real) <=
      (11*(n.factorization q : Real)-18)*Real.log (q : Real)
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_sub (by omega), Nat.cast_one]
    have hb2 : (2 : Real) <= (n.factorization q : Real) := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right hb2 (Real.log_natCast_nonneg q)]
  have he : T.sum C + B.sum C = J.sum C := Finset.sum_sdiff hsub
  linarith only [hx, hh, hsum, he]

theorem oddRadicalBudget {n p : Nat} (hn : Nat.Perfect n)
    (hp : Membership.mem n.primeFactors p) (h1 : n.factorization p = 1)
    (hh : 7*Real.log (p : Real)-35*Real.log 2 <=
        (n.primeFactors.erase p).sum
          (fun q => (11*(n.factorization q : Real)-18)*Real.log (q : Real)) +
        16*Real.log 2) :
    (radical n : Nat)^18 <= 2^51*n^11 := by
  let S := n.primeFactors
  let C := fun q => (11*(n.factorization q : Real)-18)*Real.log (q : Real)
  have hpos := hn.2
  have hd := Nat.radical_pos n
  have hp0 : forall q, Membership.mem S q -> 0 < (q : Real) :=
    fun q hq => Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors hq)
  have hN : Real.log (n : Real) = S.sum (fun q =>
      (n.factorization q : Real)*Real.log (q : Real)) := by
    have h := congrArg (fun m : Nat => (m : Real))
      (Nat.prod_primeFactors_pow_factorization hpos.ne')
    simp only [Nat.cast_prod, Nat.cast_pow] at h
    rw [h, Real.log_prod (fun q hq => (pow_pos (hp0 q hq) _).ne')]
    simp only [Real.log_pow, S]
  have hR : Real.log ((radical n : Nat) : Real) = S.sum (fun q => Real.log (q : Real)) := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod, Real.log_prod (fun q hq => (hp0 q hq).ne')]
  have hsum : S.sum C = 11*Real.log (n : Real) - 18*Real.log ((radical n : Nat) : Real) := by
    rw [hN, hR, Finset.mul_sum, Finset.mul_sum, <- Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have he := Finset.sum_erase_add S C hp
  have hcp : C p = (11*1-18)*Real.log (p : Real) := by unfold C; rw [h1, Nat.cast_one]
  rw [hcp] at he
  change 7*Real.log (p : Real)-35*Real.log 2 <= (S.erase p).sum C + 16*Real.log 2 at hh
  have hbound : 18*Real.log ((radical n : Nat) : Real) <= 51*Real.log 2+11*Real.log (n : Real) :=
    by linarith only [hh, he, hsum]
  have hr : ((radical n : Nat) : Real)^18 <= 2^51*(n : Real)^11 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    simp only [Nat.cast_ofNat]
    exact hbound
  exact_mod_cast hr

noncomputable def oddRadicalCost (b : Nat -> Nat) (q : Nat) : Real :=
  (11*(b q : Real)-18)*Real.log (q : Real)

def oddRadicalPack (J : Finset Nat) (b : Nat -> Nat) (P W : Real) : Prop :=
  forall (A : Finset Nat) (Y : Real), (forall q, Membership.mem A q -> Membership.mem J q) ->
    A.card <= 4 -> Y <= P -> (forall q, Membership.mem A q -> Y <= Real.log (q : Real)) ->
    A.sum (oddRadicalCost b) + 4*Y <= W

theorem oddRadicalBasePrice {q : Nat} {b : Nat -> Nat} (hb : 2 <= b q) :
    And (2*((b q : Real)*Real.log (q : Real)) <= oddRadicalCost b q)
      (And (4*Real.log (q : Real) <= oddRadicalCost b q)
        (4 <= b q -> 13*((b q : Real)*Real.log (q : Real)) <= 2*oddRadicalCost b q)) := by
  have hx := Real.log_natCast_nonneg q
  have h2 : (2 : Real) <= (b q : Real) := by exact_mod_cast hb
  have h := mul_le_mul_of_nonneg_right h2 hx
  unfold oddRadicalCost
  refine And.intro (by linarith only [h]) (And.intro (by linarith only [h]) ?_)
  intro h4
  have h4' : (4 : Real) <= (b q : Real) := by exact_mod_cast h4
  linarith only [mul_le_mul_of_nonneg_right h4' hx]

theorem oddRadicalJump {q : Nat} {b : Nat -> Nat} {Y : Real}
    (hb : 2 <= b q) (hc : 2*Y <= (b q : Real)*Real.log (q : Real)) :
    And (4*Y <= oddRadicalCost b q)
      (8*Y <= oddRadicalCost b q + 4*min Y (Real.log (q : Real))) := by
  have h1 := (oddRadicalBasePrice hb).1
  have h2 : 4*Y <= oddRadicalCost b q := by linarith only [hc, h1]
  refine And.intro h2 ?_
  rcases le_total Y (Real.log (q : Real)) with h | h
  . rw [min_eq_left h]
    linarith only [h2]
  . rw [min_eq_right h]
    unfold oddRadicalCost
    linarith only [hc, h]

theorem oddRadicalRowCost {r q i : Nat} {b : Nat -> Nat}
    (hq : q.Prime) (hr : r.Prime)
    (hd : Dvd.dvd (r^i) (Finset.sum (Finset.range (b q+1)) (fun j => q^j))) :
    (i : Real)*Real.log (r : Real) <= (b q : Real)*Real.log (q : Real) + Real.log 2 := by
  have hq0 := hq.pos
  have hg := geometricCost hq (b q)
  have h := Nat.le_of_dvd (lt_of_lt_of_le (pow_pos hq0 _) hg.1) hd
  have hl := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hr.pos _)) (Nat.cast_le.mpr (le_trans h hg.2.1))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  linarith only [hl]

theorem oddRadicalOrder {r q : Nat} {b : Nat -> Nat}
    (hq : q.Prime) (hr : r.Prime)
    (hd : Dvd.dvd r (Finset.sum (Finset.range (b q+1)) (fun j => q^j))) :
    Real.log (r : Real) <= (b q : Real)*Real.log (q : Real) + Real.log 2 := by
  have h := oddRadicalRowCost (b := b) (i := 1) hq hr (by rw [pow_one]; exact hd)
  rw [Nat.cast_one, one_mul] at h
  exact h

def oddRadicalGeom (b : Nat -> Nat) (q : Nat) : Nat :=
  Finset.sum (Finset.range (b q+1)) (fun j => q^j)

def oddRadicalNetwork (J : Finset Nat) (b : Nat -> Nat) (p : Nat) : Prop :=
  And p.Prime (And (p % 2 = 1)
    (And (Dvd.dvd p (J.prod (oddRadicalGeom b)))
      (forall q, Membership.mem J q -> And q.Prime (And (3 <= q)
        (And (q % 2 = 1) (And (Not (q=p)) (And (2 <= b q)
          (And (Or (b q = 2) (4 <= b q))
            (Dvd.dvd (q^2) ((p+1)*J.prod (oddRadicalGeom b)))))))))))

theorem oddRadicalNetworkOfPerfect {n p : Nat} (hn : Nat.Perfect n) (ho : Odd n)
    (hp : Membership.mem n.primeFactors p) (hb : n.factorization p = 1) :
    oddRadicalNetwork (n.primeFactors.erase p) (fun q => n.factorization q) p := by
  let J := n.primeFactors.erase p
  let b := fun q => n.factorization q
  let F := oddRadicalGeom b
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpn := (Nat.mem_primeFactors.mp hp).2.1
  have hodd : forall q, Membership.mem n.primeFactors q -> q % 2 = 1 := by
    intro q hq
    by_contra h
    have hh := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans
      (Nat.dvd_iff_mod_eq_zero.mpr (by omega : q % 2 = 0)) (Nat.mem_primeFactors.mp hq).2.1)
    have ht := Nat.odd_iff.mp ho
    omega
  have hf : F p = p+1 := by
    unfold F oddRadicalGeom b
    rw [hb, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, Nat.add_comm]
  have hprod : (p+1)*J.prod F = 2*n := by
    rw [<- hf, Finset.mul_prod_erase _ _ hp]
    have h := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
    rw [Nat.sum_divisors hn.2.ne'] at h
    exact h
  have hpd : Dvd.dvd p (J.prod F) := by
    apply (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p)).dvd_of_dvd_mul_left
    rw [hprod]
    exact dvd_mul_of_dvd_right hpn _
  have hop := hodd p hp
  refine And.intro hpp (And.intro hop (And.intro hpd ?_))
  intro q hq
  have hmq := Finset.mem_erase.mp hq
  have hpn' := Nat.mem_primeFactors.mp hmq.2
  have hoq := hodd q hmq.2
  have hq2 := hpn'.1.two_le
  have hpos := hpn'.1.factorization_pos_of_dvd hn.2.ne' hpn'.2.1
  have hpar : n.factorization q % 2 = 0 := by
    by_contra h
    have hF : Dvd.dvd 2 (F q) := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      unfold F oddRadicalGeom b
      rw [oddGeomParity hoq]
      omega
    have h1 : Dvd.dvd 2 (p+1) := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h2 := Nat.mul_dvd_mul h1 (dvd_trans hF (Finset.dvd_prod_of_mem F hq))
    change Dvd.dvd (2*2) ((p+1)*J.prod F) at h2
    rw [hprod] at h2
    have h3 := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h2)
    have h4 := Nat.odd_iff.mp ho
    omega
  have hq1 : 2 <= n.factorization q := by omega
  refine And.intro hpn'.1 (And.intro (by omega) (And.intro hoq (And.intro hmq.1
    (And.intro hq1 (And.intro (show Or (n.factorization q = 2)
      (4 <= n.factorization q) by omega) ?_)))))
  change Dvd.dvd (q^2) ((p+1)*J.prod F)
  rw [hprod]
  exact dvd_mul_of_dvd_right ((hpn'.1.pow_dvd_iff_le_factorization hn.2.ne').mpr hq1) _

theorem oddRadicalQuad {q : Nat} {b : Nat -> Nat} (h : b q = 2) :
    oddRadicalGeom b q = q^2+q+1 := by
  unfold oddRadicalGeom
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  ring

theorem oddRadicalSupplied {q : Nat} (hq : q.Prime) (T : Finset Nat) (F : Nat -> Nat)
    (h : Dvd.dvd q (T.prod F)) :
    Exists fun t => And (Membership.mem T t) (Dvd.dvd q (F t)) := by
  by_contra he
  have hc : Nat.Coprime q (T.prod F) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro t ht
    exact hq.coprime_iff_not_dvd.mpr (fun hd => he (Exists.intro t (And.intro ht hd)))
  exact hq.coprime_iff_not_dvd.mp hc h

theorem oddRadicalRemove {J A : Finset Nat} {F : Nat -> Nat} {q j : Nat} (hq : q.Prime)
    (hA : forall u, Membership.mem A u -> Membership.mem J u)
    (hn : forall u, Membership.mem A u -> Not (Dvd.dvd q (F u)))
    (hd : Dvd.dvd (q^j) (J.prod F)) :
    Dvd.dvd (q^j) ((J \ A).prod F) := by
  have hc : Nat.Coprime q (A.prod F) := Nat.coprime_prod_right_iff.mpr
    (fun t ht => hq.coprime_iff_not_dvd.mpr (hn t ht))
  apply (hc.pow_left j).dvd_of_dvd_mul_right
  rwa [Finset.prod_sdiff hA]

theorem oddPricePackOne {J : Finset Nat} {b : Nat -> Nat} {P W : Real}
    (hc : oddRadicalPack J b P W) {r : Nat}
    (hr : Membership.mem J r)
    {Y : Real} (hp : Y <= P)
    (hlr : Y <= Real.log (r : Real)) :
    oddRadicalCost b r + 4*Y <= W := by
  let A : Finset Nat := {r}
  have hm : forall j, Membership.mem A j -> Membership.mem J j := by
    intro j hj
    unfold A at hj
    simp only [Finset.mem_singleton] at hj
    subst j
    exact hr
  have hcard : A.card <= 4 := by
    unfold A

    have hlast := Finset.card_singleton r
    omega
  have hl : forall j, Membership.mem A j -> Y <= Real.log (j : Real) := by
    intro j hj
    unfold A at hj
    simp only [Finset.mem_singleton] at hj
    subst j
    exact hlr
  have hh := hc A Y hm hcard hp hl
  unfold A at hh

  rw [Finset.sum_singleton] at hh
  exact hh

theorem oddPricePackTwo {J : Finset Nat} {b : Nat -> Nat} {P W : Real}
    (hc : oddRadicalPack J b P W) {r q : Nat}
    (hr : Membership.mem J r)
    (hq : Membership.mem J q)
    (hrq : Not (r = q))
    {Y : Real} (hp : Y <= P)
    (hlr : Y <= Real.log (r : Real))
    (hlq : Y <= Real.log (q : Real)) :
    oddRadicalCost b r + (oddRadicalCost b q) + 4*Y <= W := by
  let A : Finset Nat := {r, q}
  have hm : forall j, Membership.mem A j -> Membership.mem J j := by
    intro j hj
    unfold A at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with hj | hj
    . subst j
      exact hr
    . subst j
      exact hq
  have hcard : A.card <= 4 := by
    unfold A
    have h0 := Finset.card_insert_le r ({q} : Finset Nat)
    have hlast := Finset.card_singleton q
    omega
  have hl : forall j, Membership.mem A j -> Y <= Real.log (j : Real) := by
    intro j hj
    unfold A at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with hj | hj
    . subst j
      exact hlr
    . subst j
      exact hlq
  have hh := hc A Y hm hcard hp hl
  unfold A at hh
  have hnr : Not (Membership.mem ({q} : Finset Nat) r) := by
    simp [hrq]
  rw [Finset.sum_insert hnr, Finset.sum_singleton] at hh
  exact hh

theorem oddPricePackThree {J : Finset Nat} {b : Nat -> Nat} {P W : Real}
    (hc : oddRadicalPack J b P W) {r q t : Nat}
    (hr : Membership.mem J r)
    (hq : Membership.mem J q)
    (ht : Membership.mem J t)
    (hrq : Not (r = q))
    (hrt : Not (r = t))
    (hqt : Not (q = t))
    {Y : Real} (hp : Y <= P)
    (hlr : Y <= Real.log (r : Real))
    (hlq : Y <= Real.log (q : Real))
    (hlt : Y <= Real.log (t : Real)) :
    oddRadicalCost b r + (oddRadicalCost b q + (oddRadicalCost b t)) + 4*Y <= W := by
  let A : Finset Nat := {r, q, t}
  have hm : forall j, Membership.mem A j -> Membership.mem J j := by
    intro j hj
    unfold A at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with hj | hj | hj
    . subst j
      exact hr
    . subst j
      exact hq
    . subst j
      exact ht
  have hcard : A.card <= 4 := by
    unfold A
    have h0 := Finset.card_insert_le r ({q, t} : Finset Nat)
    have h1 := Finset.card_insert_le q ({t} : Finset Nat)
    have hlast := Finset.card_singleton t
    omega
  have hl : forall j, Membership.mem A j -> Y <= Real.log (j : Real) := by
    intro j hj
    unfold A at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with hj | hj | hj
    . subst j
      exact hlr
    . subst j
      exact hlq
    . subst j
      exact hlt
  have hh := hc A Y hm hcard hp hl
  unfold A at hh
  have hnr : Not (Membership.mem ({q, t} : Finset Nat) r) := by
    simp [hrq, hrt]
  have hnq : Not (Membership.mem ({t} : Finset Nat) q) := by
    simp [hqt]
  rw [Finset.sum_insert hnr, Finset.sum_insert hnq, Finset.sum_singleton] at hh
  exact hh

theorem oddPricePackFour {J : Finset Nat} {b : Nat -> Nat} {P W : Real}
    (hc : oddRadicalPack J b P W) {r q t v : Nat}
    (hr : Membership.mem J r)
    (hq : Membership.mem J q)
    (ht : Membership.mem J t)
    (hv : Membership.mem J v)
    (hrq : Not (r = q))
    (hrt : Not (r = t))
    (hrv : Not (r = v))
    (hqt : Not (q = t))
    (hqv : Not (q = v))
    (htv : Not (t = v))
    {Y : Real} (hp : Y <= P)
    (hlr : Y <= Real.log (r : Real))
    (hlq : Y <= Real.log (q : Real))
    (hlt : Y <= Real.log (t : Real))
    (hlv : Y <= Real.log (v : Real)) :
    oddRadicalCost b r + (oddRadicalCost b q + (oddRadicalCost b t + (oddRadicalCost b v))) + 4*Y <= W := by
  let A : Finset Nat := {r, q, t, v}
  have hm : forall j, Membership.mem A j -> Membership.mem J j := by
    intro j hj
    unfold A at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with hj | hj | hj | hj
    . subst j
      exact hr
    . subst j
      exact hq
    . subst j
      exact ht
    . subst j
      exact hv
  have hcard : A.card <= 4 := by
    unfold A
    have h0 := Finset.card_insert_le r ({q, t, v} : Finset Nat)
    have h1 := Finset.card_insert_le q ({t, v} : Finset Nat)
    have h2 := Finset.card_insert_le t ({v} : Finset Nat)
    have hlast := Finset.card_singleton v
    omega
  have hl : forall j, Membership.mem A j -> Y <= Real.log (j : Real) := by
    intro j hj
    unfold A at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with hj | hj | hj | hj
    . subst j
      exact hlr
    . subst j
      exact hlq
    . subst j
      exact hlt
    . subst j
      exact hlv
  have hh := hc A Y hm hcard hp hl
  unfold A at hh
  have hnr : Not (Membership.mem ({q, t, v} : Finset Nat) r) := by
    simp [hrq, hrt, hrv]
  have hnq : Not (Membership.mem ({t, v} : Finset Nat) q) := by
    simp [hqt, hqv]
  have hnt : Not (Membership.mem ({v} : Finset Nat) t) := by
    simp [htv]
  rw [Finset.sum_insert hnr, Finset.sum_insert hnq, Finset.sum_insert hnt, Finset.sum_singleton] at hh
  exact hh

theorem oddRadicalTwoSteps {q r t : Nat} {b : Nat -> Nat}
    (hq : q.Prime) (hr : r.Prime) (ht : t.Prime) (hne : Not (r=t))
    (hd : Dvd.dvd r (oddRadicalGeom b q)) (hd' : Dvd.dvd t (oddRadicalGeom b q)) :
    Real.log (r : Real) + Real.log (t : Real) <=
      (b q : Real)*Real.log (q : Real)+Real.log 2 := by
  have hrt := ((Nat.coprime_primes hr ht).mpr hne).mul_dvd_of_dvd_of_dvd hd hd'
  have hq0 := hq.pos
  have hr0 := hr.pos
  have ht0 := ht.pos
  have hg := geometricCost hq (b q)
  have hsize := le_trans (Nat.le_of_dvd (lt_of_lt_of_le (pow_pos hq0 _) hg.1) hrt) hg.2.1
  have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hr0 ht0)) (Nat.cast_le.mpr hsize)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
  linarith only [h]

theorem oddRadicalShield {J : Finset Nat} {b : Nat -> Nat} {p r t : Nat}
    (h : oddRadicalNetwork J b p) (hr : Membership.mem J r) (ht : Membership.mem J t)
    (hb : b r = 2) (he : b t = 2)
    (hdr : Dvd.dvd p (oddRadicalGeom b r)) (hdt : Dvd.dvd r (oddRadicalGeom b t)) :
    Dvd.dvd t (J.prod (oddRadicalGeom b)) := by
  have h1 := h.2.2.2 r hr
  have h2 := h.2.2.2 t ht
  have hd := h2.2.2.2.2.2.2
  by_contra hno
  have hh := ((h2.1.coprime_iff_not_dvd.mpr hno).pow_left 2).dvd_of_dvd_mul_right hd
  rw [oddRadicalQuad hb, pow_two] at hdr
  rw [oddRadicalQuad he, pow_two] at hdt
  rw [pow_two] at hh
  exact noSquareEulerReturn h2.2.1 h2.1 h1.2.2.1 h.2.1 hdt hdr hh

theorem oddRadicalReach {r q t : Nat} (hr : r.Prime) (ht : t.Prime)
    (hq : q < t) (hd : Dvd.dvd r (q^2+q+1)) (hd' : Dvd.dvd r (t^2+t+1)) :
    Real.log (r : Real) <= Real.log (t : Real)+Real.log 2 := by
  have he : q^2+q+1 + (t-q)*(t+q+1) = t^2+t+1 := by
    have hx : t-q+q = t := Nat.sub_add_cancel hq.le
    nlinarith only [congrArg (fun x => x*(t+q+1)) hx]
  have hdd : Dvd.dvd r ((t-q)*(t+q+1)) := by
    apply (Nat.dvd_add_iff_right hd).mpr
    rwa [he]
  have hrt : r <= t*2 := by
    rcases hr.dvd_mul.mp hdd with hu | hu
    . have h := Nat.le_of_dvd (by omega : 0 < t-q) hu
      omega
    . have h := Nat.le_of_dvd (by omega : 0 < t+q+1) hu
      omega
  have hl := Real.log_le_log (Nat.cast_pos.mpr hr.pos) (Nat.cast_le.mpr hrt)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (Nat.cast_pos.mpr ht.pos).ne' (by positivity)] at hl
  exact hl

theorem oddRadicalOutside {J : Finset Nat} {b : Nat -> Nat} {p r t q : Nat}
    (h : oddRadicalNetwork J b p) (hr : Membership.mem J r)
    (ht : Membership.mem J t) (hb : b r = 2) (he : b t = 2)
    (hdr : Dvd.dvd p (oddRadicalGeom b r)) (hdt : Dvd.dvd r (oddRadicalGeom b t))
    (hnr : Not (Dvd.dvd t (oddRadicalGeom b r)))
    (hnq : Not (Dvd.dvd t (oddRadicalGeom b q))) :
    Exists fun v => And (Membership.mem J v) (And (Not (r=v))
      (And (Not (q=v)) (And (Not (t=v)) (Dvd.dvd t (oddRadicalGeom b v))))) := by
  have ht' := (h.2.2.2 t ht).1
  have hsup := oddRadicalShield h hr ht hb he hdr hdt
  cases oddRadicalSupplied ht' J _ hsup
  rename_i v hv
  have hnt : Not (Dvd.dvd t (oddRadicalGeom b t)) := by
    rw [oddRadicalQuad he]
    exact ht'.coprime_iff_not_dvd.mp oddRadicalF
  refine Exists.intro v (And.intro hv.1 (And.intro ?_ (And.intro ?_ (And.intro ?_ hv.2))))
  . intro e
    apply hnr
    rw [e]
    exact hv.2
  . intro e
    apply hnq
    rw [e]
    exact hv.2
  . intro e
    subst v
    exact hnt hv.2

theorem oddRadicalSquarePair {J : Finset Nat} {b : Nat -> Nat} {p r q t : Nat}
    {U W : Real} (h : oddRadicalNetwork J b p)
    (hc : oddRadicalPack J b (Real.log (p : Real)) W)
    (hu : 0 < U) (hP : Real.log (p : Real) = 4*U+5*Real.log 2)
    (hr : Membership.mem J r) (hq : Membership.mem J q) (ht : Membership.mem J t)
    (hrq : Not (r=q)) (hrt : Not (r=t)) (hqt : Not (q=t))
    (hb : b r = 2) (he : b t = 2) (horder : b q = 2 -> q < t)
    (hdr : Dvd.dvd p (oddRadicalGeom b r))
    (hdq : Dvd.dvd r (oddRadicalGeom b q))
    (hdt : Dvd.dvd r (oddRadicalGeom b t)) :
    28*U <= W := by
  have h1 := h.2.2.2 r hr
  have h2 := h.2.2.2 q hq
  have h3 := h.2.2.2 t ht
  have hL := Real.log_nonneg (by norm_num : (1 : Real) <= 2)
  have hp0 := Real.log_natCast_nonneg p
  have hr0 := Real.log_natCast_nonneg r
  have hq0 := Real.log_natCast_nonneg q
  have ht0 := Real.log_natCast_nonneg t
  have hR := oddRadicalOrder (b := b) h1.1 h.1 hdr
  have hQ := oddRadicalOrder (b := b) h2.1 h1.1 hdq
  have hT := oddRadicalOrder (b := b) h3.1 h1.1 hdt
  rw [hb, Nat.cast_ofNat] at hR
  rw [he, Nat.cast_ofNat] at hT
  have hr1 : 2*U+2*Real.log 2 <= Real.log (r : Real) := by linarith only [hP, hR]
  have ht1 : U <= Real.log (t : Real) := by linarith only [hr1, hT, hL]
  have hp1 : 2*U <= Real.log (p : Real) := by linarith only [hu, hP, hL]
  have hcr := (oddRadicalBasePrice h1.2.2.2.2.1).2.1
  have hct := (oddRadicalBasePrice h3.2.2.2.2.1).2.1
  have hcq := oddRadicalBasePrice h2.2.2.2.2.1
  have hlow := oddPricePackThree hc hr hq ht hrq hrt hqt hp0 hr0 hq0 ht0
  have hlarge : b q = 2 -> Real.log (r : Real) <= Real.log (t : Real)+Real.log 2 := by
    intro heq
    exact oddRadicalReach h1.1 h3.1 (horder heq)
      (by rwa [<- oddRadicalQuad heq]) (by rwa [<- oddRadicalQuad he])
  by_cases hnr : Dvd.dvd t (oddRadicalGeom b r)
  . have hpt := oddRadicalTwoSteps (b := b) h1.1 h.1 h3.1
      (Ne.symm h3.2.2.2.1) hdr hnr
    rw [hb, Nat.cast_ofNat] at hpt
    rcases h2.2.2.2.2.2.1 with hq2 | hq4
    . linarith only [hlow, hpt, hcr, hct, hcq.2.1, hq0, hlarge hq2, hL, hP, hu]
    . linarith only [hlow, hpt, hcr, hct, hcq.2.2 hq4, hQ, ht1, hL, hP, hu]
  by_cases hnq : Dvd.dvd t (oddRadicalGeom b q)
  . have hrt' := oddRadicalTwoSteps (b := b) h2.1 h1.1 h3.1 hrt hdq hnq
    rcases h2.2.2.2.2.2.1 with hq2 | hq4
    . have htl := hlarge hq2
      rw [hq2, Nat.cast_ofNat] at hrt'
      have hh := oddPricePackThree hc hr hq ht hrq hrt hqt hp1
        (by linarith only [hr1, hL]) (by linarith only [hr1, hL, htl, hrt'])
        (by linarith only [hr1, hL, htl])
      linarith only [hh, hcr, hct, hcq.2.1, hr1, htl, hrt', hL, hu]
    . linarith only [hlow, hcr, hct, hcq.2.2 hq4, hrt', hr1, ht1, hL, hu]
  cases oddRadicalOutside h hr ht hb he hdr hdt hnr hnq
  rename_i v hv
  have h4 := h.2.2.2 v hv.1
  have hv1 := oddRadicalOrder (b := b) h4.1 h3.1 hv.2.2.2.2
  have hcost := (oddRadicalBasePrice h4.2.2.2.2.1).1
  have hcut (Y : Real) := oddPricePackFour (Y := Y) hc hr hq ht hv.1 hrq hrt hv.2.1 hqt hv.2.2.1 hv.2.2.2.1
  rcases h2.2.2.2.2.2.1 with hq2 | hq4
  . have htl := hlarge hq2
    have hq1 : U <= Real.log (q : Real) := by
      rw [hq2, Nat.cast_ofNat] at hQ
      linarith only [hr1, hL, hQ]
    have hv2 := (oddRadicalJump (Y := U) h4.2.2.2.2.1
      (by linarith only [hr1, htl, hv1])).2
    have hm := min_le_left U (Real.log (v : Real))
    have hh := hcut _ (le_trans hm (by linarith only [hp1, hu]))
      (le_trans hm (by linarith only [hr1, hL, hu])) (le_trans hm hq1)
      (le_trans hm ht1) (min_le_right _ _)
    linarith only [hh, hv2, hcr, hct, hcq.2.1, hr1, htl, hq1, hL]
  . let M := min (U/2) (Real.log (q : Real))
    have hm : M <= U/2 := min_le_left _ _
    have hm' : M <= Real.log (q : Real) := min_le_right _ _
    have hq1 : 15*U <= oddRadicalCost b q + 4*M := by
      unfold M
      rcases le_total (U/2) (Real.log (q : Real)) with hl | hl
      . rw [min_eq_left hl]
        linarith only [hcq.2.2 hq4, hQ, hr1, hL]
      . rw [min_eq_right hl]
        unfold oddRadicalCost
        linarith only [hl, hQ, hr1, hL]
    have hmin := min_le_left M (Real.log (v : Real))
    have hh := hcut _ (le_trans hmin (by linarith only [hm, hp1, hu]))
      (le_trans hmin (by linarith only [hm, hr1, hL, hu])) (le_trans hmin hm')
      (le_trans hmin (by linarith only [hm, ht1, hu])) (min_le_right _ _)
    have hv2 : 2*U + 4*M <= oddRadicalCost b v + 4*min M (Real.log (v : Real)) +
        (11/2)*Real.log 2 := by
      rcases le_total M (Real.log (v : Real)) with hl | hl
      . rw [min_eq_left hl]
        linarith only [hcost, hv1, ht1, hL]
      . rw [min_eq_right hl]
        unfold oddRadicalCost
        linarith only [hl, hm, hv1, hT, hr1]
    linarith only [hh, hv2, hcr, hct, hr1, hT, hq1, hL, hu]

theorem oddRadicalTwoCopies {J : Finset Nat} {b : Nat -> Nat} {p r t : Nat}
    {U W : Real} (h : oddRadicalNetwork J b p)
    (hc : oddRadicalPack J b (Real.log (p : Real)) W)
    (hu : 0 < U) (hP : Real.log (p : Real) = 4*U+5*Real.log 2)
    (hr : Membership.mem J r) (ht : Membership.mem J t) (hrt : Not (r=t))
    (hb : b r = 2) (he : b t = 2)
    (hdr : Dvd.dvd p (oddRadicalGeom b r)) (hdt : Dvd.dvd (r^2) (oddRadicalGeom b t)) :
    28*U <= W := by
  have h1 := h.2.2.2 r hr
  have h3 := h.2.2.2 t ht
  have hL := Real.log_nonneg (by norm_num : (1 : Real) <= 2)
  have hr1 := oddRadicalOrder (b := b) h1.1 h.1 hdr
  rw [hb, Nat.cast_ofNat] at hr1
  have hr2 : 2*U+2*Real.log 2 <= Real.log (r : Real) := by linarith only [hP, hr1]
  have ht1 : r <= t := by
    have hdt' := hdt
    rw [oddRadicalQuad he] at hdt'
    have hl := Nat.le_of_dvd (by omega : 0 < t^2+t+1) hdt'
    by_contra! hf
    have hh := Nat.pow_le_pow_left (show t+1 <= r by omega) 2
    nlinarith only [hl, hh, h3.2.1]
  have ht2 := Real.log_le_log (Nat.cast_pos.mpr h1.1.pos) (Nat.cast_le.mpr ht1)
  have hcr := (oddRadicalBasePrice h1.2.2.2.2.1).2.1
  have hct := (oddRadicalBasePrice h3.2.2.2.2.1).2.1
  have hp2 : 2*U <= Real.log (p : Real) := by linarith only [hu, hP, hL]
  have hrd : 2*U <= Real.log (r : Real) := by linarith only [hr2, hL]
  have htd := le_trans hrd ht2
  by_cases hnr : Dvd.dvd t (oddRadicalGeom b r)
  . have hpt := oddRadicalTwoSteps (b := b) h1.1 h.1 h3.1
      (Ne.symm h3.2.2.2.1) hdr hnr
    rw [hb, Nat.cast_ofNat] at hpt
    have hh := oddPricePackTwo hc hr ht hrt hp2 hrd htd
    linarith only [hh, hpt, ht2, hcr, hct, hP, hL, hu]
  have hnt : Not (Dvd.dvd t (oddRadicalGeom b t)) := by
    rw [oddRadicalQuad he]
    exact h3.1.coprime_iff_not_dvd.mp oddRadicalF
  have hthird : forall (v : Nat) (X : Real), Membership.mem J v -> Not (r=v) ->
      Not (t=v) -> X <= 2*U -> 2*X <= (b v : Real)*Real.log (v : Real) ->
      4*Real.log (r : Real)+4*Real.log (t : Real)+8*X <= W := by
    intro v X hv hrv htv hx hl
    have hj := (oddRadicalJump (h.2.2.2 v hv).2.2.2.2.1 hl).2
    have hm := le_trans (min_le_left X (Real.log (v : Real))) hx
    have hh := oddPricePackThree hc hr ht hv hrt hrv htv (le_trans hm hp2)
      (le_trans hm hrd) (le_trans hm htd) (min_le_right _ _)
    linarith only [hh, hj, hcr, hct]
  by_cases hret : Dvd.dvd t (p+1)
  . have hdt1 : Dvd.dvd r (oddRadicalGeom b t) :=
      dvd_trans (by rw [pow_two]; exact Nat.dvd_mul_right _ _) hdt
    cases oddRadicalOutside h hr ht hb he hdr hdt1 hnr hnt
    rename_i v hv
    have hv1 := oddRadicalOrder (b := b) (h.2.2.2 v hv.1).1 h3.1 hv.2.2.2.2
    have hp0 := h.1.pos
    have ht0 := h3.1.pos
    have hsize : p^2 <= 81*t^3 := by
      rw [oddRadicalQuad he] at hdt
      rw [oddRadicalQuad hb] at hdr
      cases hdt
      rename_i d hd
      cases hdr
      rename_i m hm
      have hm' : m*p = r^2+r+1 := by rw [hm, Nat.mul_comm]
      have hd' : d*r^2 = t^2+t+1 := by rw [hd, Nat.mul_comm]
      have hm0 := Nat.pos_of_mul_pos_right (show 0 < m*p by rw [hm']; omega)
      have hd0 := Nat.pos_of_mul_pos_right (show 0 < d*r^2 by rw [hd']; omega)
      exact radicalDoubleSupply h3.2.1 hm0 hd0 h1.2.1 hm' hd' hret
    have hs := le_trans hsize (Nat.mul_le_mul_right _ (by decide : 81 <= (2 : Nat)^7))
    have hl := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hp0 2)) (Nat.cast_le.mpr hs)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hl
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow] at hl
    simp only [Nat.cast_ofNat] at hl
    have hh := hthird v (4*U/3) hv.1 hv.2.1 hv.2.2.2.1
      (by linarith only [hu]) (by linarith only [hv1, hl, hP])
    linarith only [hh, hr2, hP, hl, hu, hL]
  have hcol := ((h3.1.coprime_iff_not_dvd.mpr hret).pow_left 2).dvd_of_dvd_mul_left
    h3.2.2.2.2.2.2
  let A : Finset Nat := {r,t}
  have hsub : forall v, Membership.mem A v -> Membership.mem J v := by
    intro v hv
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv
    . rwa [hv]
    . rwa [hv]
  have hno : forall v, Membership.mem A v -> Not (Dvd.dvd t (oddRadicalGeom b v)) := by
    intro v hv
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv
    . rwa [hv]
    . rwa [hv]
  have hd := oddRadicalRemove h3.1 hsub hno hcol
  have hrest : forall v, Membership.mem (J \ A) v ->
      And (Membership.mem J v) (And (Not (r=v)) (Not (t=v))) := by
    intro v hv
    have hmv := Finset.mem_sdiff.mp hv
    refine And.intro hmv.1 (And.intro ?_ ?_)
    . intro hv'
      apply hmv.2
      rw [<- hv']
      exact Finset.mem_insert_self _ _
    . intro hv'
      apply hmv.2
      rw [<- hv']
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rcases supplierPairOrDouble h3.1 (J \ A) (oddRadicalGeom b) hd with hv | hw
  . cases hv
    rename_i v hhv
    have hm := hrest v hhv.1
    have hv1 := oddRadicalRowCost (b := b) (i := 2) (h.2.2.2 v hm.1).1 h3.1 hhv.2
    rw [Nat.cast_ofNat] at hv1
    have hh := hthird v (2*U) hm.1 hm.2.1 hm.2.2 le_rfl
      (by linarith only [hv1, ht2, hr2, hL])
    linarith only [hh, htd, hrd, hu]
  . cases hw
    rename_i v hw
    cases hw
    rename_i w hs
    have hmv := hrest v hs.1
    have hmw := hrest w hs.2.1
    have hpair : forall j, Membership.mem J j -> Dvd.dvd t (oddRadicalGeom b j) ->
        And (4*U <= oddRadicalCost b j)
          (8*U <= oddRadicalCost b j + 4*min U (Real.log (j : Real))) := by
      intro j hj hdiv
      have hrow := h.2.2.2 j hj
      have hval := oddRadicalOrder (b := b) hrow.1 h3.1 hdiv
      exact oddRadicalJump hrow.2.2.2.2.1 (by linarith only [hval, ht2, hr2, hL])
    have hv := hpair v hmv.1 hs.2.2.2.1
    have hw := hpair w hmw.1 hs.2.2.2.2
    let X := min (min U (Real.log (v : Real))) (min U (Real.log (w : Real)))
    have hx : X <= min U (Real.log (v : Real)) := min_le_left _ _
    have hy : X <= min U (Real.log (w : Real)) := min_le_right _ _
    have hm : X <= 2*U := le_trans (le_trans hx (min_le_left _ _)) (by linarith only [hu])
    have hh := oddPricePackFour hc hr ht hmv.1 hmw.1 hrt hmv.2.1 hmw.2.1
      hmv.2.2 hmw.2.2 hs.2.2.1 (le_trans hm hp2) (le_trans hm hrd)
      (le_trans hm htd) (le_trans hx (min_le_right _ _)) (le_trans hy (min_le_right _ _))
    unfold X at hh
    rcases le_total (min U (Real.log (v : Real))) (min U (Real.log (w : Real))) with hl | hl
    . rw [min_eq_left hl] at hh
      linarith only [hh, hv.2, hw.1, hcr, hct, hrd, htd]
    . rw [min_eq_right hl] at hh
      linarith only [hh, hv.1, hw.2, hcr, hct, hrd, htd]

theorem oddRadicalCutCases {J : Finset Nat} {b : Nat -> Nat} {p : Nat} {U W : Real}
    (h : oddRadicalNetwork J b p)
    (hc : oddRadicalPack J b (Real.log (p : Real)) W)
    (hu : 0 < U) (hP : Real.log (p : Real) = 4*U+5*Real.log 2) :
    28*U <= W := by
  cases oddRadicalSupplied h.1 J _ h.2.2.1
  rename_i r hdr
  have hr := hdr.1
  have h1 := h.2.2.2 r hr
  have hR := oddRadicalOrder (b := b) h1.1 h.1 hdr.2
  have hL := Real.log_nonneg (by norm_num : (1 : Real) <= 2)
  have hp0 := Real.log_natCast_nonneg p
  have hr0 := Real.log_natCast_nonneg r
  have hcr := oddRadicalBasePrice h1.2.2.2.2.1
  rcases h1.2.2.2.2.2.1 with hb | hb
  case inr =>
    have hm : U/2 <= Real.log (p : Real) := by linarith only [hu, hP, hL]
    rcases le_total (U/2) (Real.log (r : Real)) with hl | hl
    . have hh := oddPricePackOne hc hr hm hl
      linarith only [hh, hcr.2.2 hb, hR, hP, hL]
    . have hh := oddPricePackOne hc hr (le_trans hl hm) le_rfl
      unfold oddRadicalCost at hh
      linarith only [hh, hl, hP, hR, hL, hu]
  rw [hb, Nat.cast_ofNat] at hR
  have hr1 : 2*U+2*Real.log 2 <= Real.log (r : Real) := by linarith only [hR, hP]
  have hnr : Not (Dvd.dvd r (p+1)) := by
    have hd := hdr.2
    rw [oddRadicalQuad hb] at hd
    cases hd
    rename_i m hm
    have hm' : m*p = r^2+r+1 := by rw [hm, Nat.mul_comm]
    exact oddRadicalNoReturn h1.2.1 h1.2.2.1 h.2.1 hm'
  have hcol := ((h1.1.coprime_iff_not_dvd.mpr hnr).pow_left 2).dvd_of_dvd_mul_left
    h1.2.2.2.2.2.2
  have hself : Not (Dvd.dvd r (oddRadicalGeom b r)) := by
    rw [oddRadicalQuad hb]
    exact h1.1.coprime_iff_not_dvd.mp oddRadicalF
  have hsep : forall q, Dvd.dvd r (oddRadicalGeom b q) -> Not (r=q) := by
    intro q hq he
    subst q
    exact hself hq
  rcases supplierPairOrDouble h1.1 J (oddRadicalGeom b) hcol with hsole | hpair
  . cases hsole
    rename_i q hq
    have hrq := hsep q (dvd_trans (by rw [pow_two]; exact Nat.dvd_mul_right _ _) hq.2)
    have h2 := h.2.2.2 q hq.1
    rcases h2.2.2.2.2.2.1 with ha | ha
    . exact oddRadicalTwoCopies h hc hu hP hr hq.1 hrq hb ha hdr.2 hq.2
    . have hh := oddPricePackTwo hc hr hq.1 hrq hp0 hr0 (Real.log_natCast_nonneg q)
      have hv := oddRadicalRowCost (b := b) (i := 2) h2.1 h1.1 hq.2
      rw [Nat.cast_ofNat] at hv
      have hq1 := (oddRadicalBasePrice h2.2.2.2.2.1).2.2 ha
      linarith only [hh, hv, hq1, hcr.2.1, hr1, hu, hL]
  . cases hpair
    rename_i q ht
    cases ht
    rename_i t ht
    have hrq := hsep q ht.2.2.2.1
    have hrt := hsep t ht.2.2.2.2
    have hqt := ht.2.2.1
    have h2 := h.2.2.2 q ht.1
    have h3 := h.2.2.2 t ht.2.1
    rcases h2.2.2.2.2.2.1 with hq2 | hq4
    . rcases h3.2.2.2.2.2.1 with ht2 | ht4
      . rcases lt_or_gt_of_ne hqt with hl | hl
        . exact oddRadicalSquarePair h hc hu hP hr ht.1 ht.2.1 hrq hrt hqt hb ht2
            (fun _ => hl) hdr.2 ht.2.2.2.1 ht.2.2.2.2
        . exact oddRadicalSquarePair h hc hu hP hr ht.2.1 ht.1 hrt hrq (Ne.symm hqt) hb hq2
            (fun _ => hl) hdr.2 ht.2.2.2.2 ht.2.2.2.1
      . exact oddRadicalSquarePair h hc hu hP hr ht.2.1 ht.1 hrt hrq (Ne.symm hqt) hb hq2
          (by intro he; omega) hdr.2 ht.2.2.2.2 ht.2.2.2.1
    . rcases h3.2.2.2.2.2.1 with ht2 | ht4
      . exact oddRadicalSquarePair h hc hu hP hr ht.1 ht.2.1 hrq hrt hqt hb ht2
          (by intro he; omega) hdr.2 ht.2.2.2.1 ht.2.2.2.2
      . have hh := oddPricePackThree hc hr ht.1 ht.2.1 hrq hrt hqt hp0 hr0
          (Real.log_natCast_nonneg q) (Real.log_natCast_nonneg t)
        have hv := oddRadicalOrder (b := b) h2.1 h1.1 ht.2.2.2.1
        have hw := oddRadicalOrder (b := b) h3.1 h1.1 ht.2.2.2.2
        have hq1 := (oddRadicalBasePrice h2.2.2.2.2.1).2.2 hq4
        have ht1 := (oddRadicalBasePrice h3.2.2.2.2.1).2.2 ht4
        linarith only [hh, hv, hw, hq1, ht1, hcr.2.1, hr1, hu, hL]

theorem oddPerfectRadicalCut {n : Nat} (hn : Nat.Perfect n) (ho : Odd n) :
    (radical n : Nat)^18 <= 2^51*n^11 := by
  by_cases h : Exists fun p => And (Membership.mem n.primeFactors p) (n.factorization p = 1)
  . cases h
    rename_i p hp
    let J := n.primeFactors.erase p
    let b := fun q => n.factorization q
    let U := (Real.log (p : Real)-5*Real.log 2)/4
    let W := J.sum (oddRadicalCost b)+16*Real.log 2
    have hnet : oddRadicalNetwork J b p := oddRadicalNetworkOfPerfect hn ho hp.1 hp.2
    have hb : forall q, Membership.mem J q -> 2 <= n.factorization q :=
      fun q hq => (hnet.2.2.2 q hq).2.2.2.2.1
    have hc : oddRadicalPack J b (Real.log (p : Real)) W :=
      oddRadicalWeightedCut hn ho hp.1 hb
    apply oddRadicalBudget hn hp.1 hp.2
    change 7*Real.log (p : Real)-35*Real.log 2 <= W
    have hP : Real.log (p : Real) = 4*U+5*Real.log 2 := by unfold U; ring
    by_cases hu : 0 < U
    . linarith only [oddRadicalCutCases hnet hc hu hP, hP]
    . have hn0 : 0 <= J.sum (oddRadicalCost b) := by
        apply Finset.sum_nonneg
        intro q hq
        have hh : 2 <= b q := hb q hq
        exact le_trans (mul_nonneg (by norm_num) (Real.log_natCast_nonneg q))
          (oddRadicalBasePrice hh).2.1
      have hw : 0 <= W := add_nonneg hn0
        (mul_nonneg (by norm_num) (Real.log_nonneg one_le_two))
      linarith only [le_of_not_gt hu, hw, hP]
  . have hall : forall q, Membership.mem n.primeFactors q -> 2 <= n.factorization q := by
      intro q hq
      have hq' := Nat.mem_primeFactors.mp hq
      have h1 := hq'.1.factorization_pos_of_dvd hn.2.ne' hq'.2.1
      have h2 : Not (n.factorization q = 1) :=
        fun he => h (Exists.intro q (And.intro hq he))
      omega
    have hb := (oddRadicalExcess hn.2 hall).1
    calc
      _ = ((radical n : Nat)^2)^9 := by ring
      _ <= n^9 := Nat.pow_le_pow_left hb _
      _ <= n^11 := Nat.pow_le_pow_right hn.2 (by decide)
      _ <= 2^51*n^11 := Nat.le_mul_of_pos_left _ (by decide)

end Robin1984.OddPerfect

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R3.H1 := by
  intro n hn ho
  exact Robin1984.OddPerfect.oddPerfectRadicalCut hn ho
