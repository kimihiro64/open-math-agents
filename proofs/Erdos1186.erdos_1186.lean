import FormalConjectures.ErdosProblems.«1186»

/-!
Dyadic interval estimates for Erdos 1186

A positive series F(k) with F(k)/320 <= delta(k) <= F(k).
Each finite sum already certifies a lower bound with the same absolute
factor. The estimate does not give an elementary decay law in k.

For the answer, use the finite word products in weight, their log loss
deficit, and a sequence of positive gains towards successive dyadic
averages. No extremum or optimization over colourings occurs in F.
The key estimate is all_average. At one fixed cutoff choose steps
coprime to its factorial, and use a different band for each scale.
The large-prime part of a step determines the unique containing
window stride. The resulting simultaneous bound on finite averages
does not follow just from taking the lower limit of a sequence.

No convergence assumption on the extremal densities is used.
The series has no claimed effective tail bound.

Submitted by @kimihiro64 with Codex. The prior sparse prediction
approach in PR 265373 concerns a different series criterion.
-/

open Finset Filter
namespace RoughAP
noncomputable section

def atoms (s : Finset Nat) : Nat := s.prod (fun p => p)
def harmonicMass (s : Finset Nat) : Real :=
  s.powerset.sum (fun a => 1 / (atoms a : Real))

theorem atoms_pos {s : Finset Nat} (hs : forall p, Membership.mem s p -> Nat.Prime p) :
    0 < atoms s :=
  Finset.prod_pos (fun p hp => (hs p hp).pos)

theorem moment_eq (s : Finset Nat) (hs : forall p, Membership.mem s p -> Nat.Prime p) :
    s.powerset.sum (fun a => Real.log (atoms a) / (atoms a : Real)) =
      harmonicMass s * s.sum (fun p => Real.log p / (p + 1 : Real)) := by
  induction s using Finset.induction_on with
  | empty => simp [atoms]
  | @insert p s hp ih =>
    have hs' : forall q, Membership.mem s q -> Nat.Prime q :=
      fun q hq => hs q (mem_insert_of_mem hq)
    have hp' : 0 < (p : Real) := by exact_mod_cast (hs p (mem_insert_self _ _)).pos
    have split : (insert p s).powerset.sum
        (fun a => Real.log (atoms a) / (atoms a : Real)) =
        s.powerset.sum (fun a => Real.log (atoms a) / (atoms a : Real)) +
        (Real.log p / p) * harmonicMass s +
        (1 / (p : Real)) * s.powerset.sum
          (fun a => Real.log (atoms a) / (atoms a : Real)) := by
      rw [sum_powerset_insert hp, add_assoc]
      congr 1
      unfold harmonicMass
      rw [Finset.mul_sum, Finset.mul_sum, <- Finset.sum_add_distrib]
      apply sum_congr rfl
      intro a ha
      have sub := mem_powerset.mp ha
      have hpa : Not (Membership.mem a p) := fun h => hp (sub h)
      have ap : 0 < (atoms a : Real) := by
        exact_mod_cast atoms_pos (s := a) (fun q hq => hs' q (sub hq))
      have eq : atoms (insert p a) = p * atoms a := prod_insert hpa
      rw [eq, Nat.cast_mul, Real.log_mul hp'.ne' ap.ne']
      field_simp
      <;> ring
    have mass : harmonicMass (insert p s) =
        harmonicMass s + (1 / (p : Real)) * harmonicMass s := by
      unfold harmonicMass
      rw [sum_powerset_insert hp, Finset.mul_sum]
      congr 1
      apply sum_congr rfl
      intro a ha
      have hpa : Not (Membership.mem a p) := fun h => hp (mem_powerset.mp ha h)
      have eq : atoms (insert p a) = p * atoms a := prod_insert hpa
      rw [eq, Nat.cast_mul, one_div, mul_inv]
      simp [one_div]
    rw [split, mass, sum_insert hp, ih hs']
    have hp1 : 0 < (p : Real) + 1 := by positivity
    field_simp
    <;> ring

theorem prime_log_sum (y : Nat) (hy : 1 < y) :
    (Nat.factorial y).primeFactors.sum (fun p => Real.log p / (p + 1 : Real)) <=
      2 * Real.log y := by
  have yr : 0 < (y : Real) := by exact_mod_cast (show 0 < y by omega)
  let N := Nat.factorial y
  have hn : 0 < N := Nat.factorial_pos y
  have fac : N.primeFactors.prod (fun p => p ^ N.factorization p) = N := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn.ne'
  have facR := congrArg (fun m : Nat => Real.log m) fac
  simp only [Nat.cast_prod, Nat.cast_pow] at facR
  rw [Real.log_prod (by
    intro p hp
    have hpr : 0 < (p : Real) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    exact (pow_pos hpr _).ne')] at facR
  simp only [Real.log_pow] at facR
  have lN : Real.log N <= (y : Real) * Real.log y := by
    have h : (N : Real) <= (y : Real)^y := by exact_mod_cast Nat.factorial_le_pow y
    rw [<- Real.log_pow]
    exact Real.log_le_log (by positivity) h
  apply le_of_mul_le_mul_left _ yr
  rw [Finset.mul_sum]
  calc
    _ <= 2 * N.primeFactors.sum
        (fun p => (N.factorization p : Real) * Real.log p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      have pr := Nat.prime_of_mem_primeFactors hp
      have py : p <= y := pr.dvd_factorial.mp (Nat.mem_primeFactors.mp hp).2.1
      have le : y / p <= N.factorization p := by
        unfold N
        rw [Nat.factorization_factorial pr (b := Nat.log p y + 2) (by omega)]
        have h : Membership.mem (Ico 1 (Nat.log p y + 2)) 1 := mem_Ico.mpr (by omega)
        simpa only [pow_one] using Finset.single_le_sum
          (f := fun i => y / p^i) (fun _ _ => Nat.zero_le _) h
      have lp := Nat.div_mul_le_self y p
      have cp : y <= 2 * (N.factorization p * (p + 1)) := by
        have h1 := Nat.lt_div_mul_add (a := y) pr.pos
        have h2 := Nat.mul_le_mul_right p le
        have h3 := Nat.mul_le_mul_right p (Nat.div_pos py pr.pos)
        nlinarith
      have cp' : (y : Real) <= 2 * ((N.factorization p : Real) * ((p : Real) + 1)) :=
        by exact_mod_cast cp
      rw [<- mul_div_assoc, div_eq_mul_inv]
      have hpos : 0 < (p : Real) + 1 := by positivity
      apply le_of_mul_le_mul_right _ hpos
      rw [mul_assoc, show (Inv.inv ((p : Real) + 1)) * ((p : Real) + 1) = 1 by field_simp, mul_one]
      nlinarith only [mul_le_mul_of_nonneg_right cp' (Real.log_natCast_nonneg p)]
    _ <= _ := by rw [facR]; linarith

end
end RoughAP

open Finset
namespace RoughAP
noncomputable section

theorem mass_bound (y : Nat) (hy : 1 < y) :
    harmonicMass (Nat.factorial y).primeFactors <= 2 * (1 + 4 * Real.log y) := by
  let s := (Nat.factorial y).primeFactors
  have hs : forall p, Membership.mem s p -> Nat.Prime p :=
    fun _ h => Nat.prime_of_mem_primeFactors h
  have ly : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  have hn : 0 <= harmonicMass s := by
    unfold harmonicMass
    exact sum_nonneg (fun i hi => by positivity)
  have hm := moment_eq s hs
  have hpr : s.sum (fun p => Real.log p / (p + 1 : Real)) <= 2 * Real.log y :=
    prime_log_sum y hy
  let cut := s.powerset.filter (fun a => atoms a <= y^4)
  have inj : Set.InjOn atoms (cut : Set (Finset Nat)) := by
    intro a ha b hb he
    have ha' := mem_powerset.mp (mem_filter.mp ha).1
    have hb' := mem_powerset.mp (mem_filter.mp hb).1
    have fa : (atoms a).primeFactors = a :=
      Nat.primeFactors_prod (fun p hp => hs p (ha' hp))
    have fb : (atoms b).primeFactors = b :=
      Nat.primeFactors_prod (fun p hp => hs p (hb' hp))
    exact fa.symm.trans ((congrArg Nat.primeFactors he).trans fb)
  have sub : forall {t}, Membership.mem (cut.image atoms) t -> Membership.mem (Icc 1 (y^4)) t := by
    intro t ht
    obtain ha := mem_image.mp ht
    let a := ha.choose
    have haa : atoms a = t := ha.choose_spec.2
    have ha1 : Membership.mem cut a := ha.choose_spec.1
    rw [<- haa]
    have hh := mem_filter.mp ha1
    exact mem_Icc.mpr (And.intro (atoms_pos (fun p hp => hs p (mem_powerset.mp hh.1 hp))) hh.2)
  have small : cut.sum (fun a => 1 / (atoms a : Real)) <= 1 + 4 * Real.log y := by
    have le := Finset.sum_le_sum_of_subset_of_nonneg
      (s := cut.image atoms) (t := Icc 1 (y^4)) (f := fun d : Nat => 1 / (d : Real))
      (fun {_} hi => sub hi) (fun i _ _ => by positivity)
    rw [Finset.sum_image inj] at le
    have e : (harmonic (y^4) : Real) =
        (Icc 1 (y^4)).sum (fun i => 1 / (i : Real)) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      simp [one_div]
    have h := harmonic_le_one_add_log (y^4)
    rw [e, Nat.cast_pow, Real.log_pow] at h
    norm_num at h
    exact le.trans (by simpa only [one_div] using h)
  have big : 4 * Real.log y * (harmonicMass s -
        cut.sum (fun a => 1 / (atoms a : Real))) <=
      s.powerset.sum (fun a => Real.log (atoms a) / (atoms a : Real)) := by
    unfold harmonicMass cut
    rw [sum_filter, <- sum_sub_distrib, Finset.mul_sum]
    apply sum_le_sum
    intro a ha
    split
    next => simp only [sub_self, mul_zero]; exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)
    next h =>
      have ha' : (y : Real)^4 <= atoms a := by
        exact_mod_cast le_of_not_ge h
      have l := Real.log_le_log (by positivity : (0 : Real) < (y : Real)^4) ha'
      rw [Real.log_pow] at l
      norm_num at l
      rw [sub_zero, <- mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right l (by positivity)
  rw [hm] at big
  apply le_of_mul_le_mul_left _ ly
  change Real.log y * harmonicMass s <= _
  nlinarith only [big.trans (mul_le_mul_of_nonneg_left hpr hn),
    mul_le_mul_of_nonneg_left small ly.le]

def sqFactor (p : Nat) : Real := 1 - 1 / (p : Real)^2

theorem all_sq (y : Nat) (hy : 1 <= y) :
    (Icc 2 y).prod sqFactor = ((y : Real)+1) / (2 * y) := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ y hy ih =>
    rw [prod_Icc_succ_top (by omega : 2 <= y + 1), ih]
    unfold sqFactor
    push_cast
    have yy : (0 : Real) < y := by exact_mod_cast hy
    field_simp
    <;> ring

theorem sieve_mass (y : Nat) (hy : 1 < y) :
    (Nat.factorial y : Real) <=
      (Nat.totient (Nat.factorial y) : Real) * (4 * (1 + 4 * Real.log y)) := by
  let n := Nat.factorial y
  let s := n.primeFactors
  have hn : 0 < (n : Real) := by exact_mod_cast Nat.factorial_pos y
  have sub : forall p, Membership.mem s p -> Membership.mem (Icc 2 y) p := by
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    exact mem_Icc.mpr (And.intro h.two_le (h.dvd_factorial.mp (Nat.mem_primeFactors.mp hp).2.1))
  have nn : forall p, Membership.mem (Icc 2 y) p -> 0 <= sqFactor p := by
    intro p hp
    have h : (2 : Real) <= p := by exact_mod_cast (mem_Icc.mp hp).1
    unfold sqFactor
    apply sub_nonneg.mpr
    have h2 : (1 : Real) <= (p : Real)^2 := by nlinarith
    simpa using one_div_le_one_div_of_le (by norm_num : (0:Real) < 1) h2
  have h1 : 1/2 <= s.prod sqFactor := by
    have hm : ((Icc 2 y) \ s).prod sqFactor <= (1 : Real) := by
      apply prod_le_one
      . exact fun p hp => nn p (mem_sdiff.mp hp).1
      . intro p _
        unfold sqFactor
        exact sub_le_self _ (by positivity)
    have eq : ((Icc 2 y) \ s).prod sqFactor * s.prod sqFactor = (Icc 2 y).prod sqFactor := Finset.prod_sdiff (fun {_} h => sub _ h)
    rw [all_sq y hy.le] at eq
    have hh := mul_le_mul_of_nonneg_right hm
      (Finset.prod_nonneg (fun p hp => nn p (sub p hp)))
    rw [eq,one_mul] at hh
    apply le_trans _ hh
    have yy : (0 : Real) < y := by exact_mod_cast (show 0 < y by omega)
    field_simp
    <;> linarith
  have e : (Nat.totient n : Real) * harmonicMass s = (n : Real) * s.prod sqFactor := by
    have he := Nat.totient_eq_mul_prod_factors n
    have he' := congrArg (fun q : Rat => (q : Real)) he
    push_cast at he'
    have hm : harmonicMass s = s.prod (fun p => 1 + 1 / (p : Real)) := by
      rw [prod_one_add]
      unfold harmonicMass
      apply Finset.sum_congr rfl
      intro a _
      simp [atoms, one_div, Finset.prod_inv_distrib]
    rw [he',hm,mul_assoc]
    congr 1
    change s.prod _ * s.prod _ = _
    rw [<- prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hp' : (0 : Real) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    unfold sqFactor
    field_simp
    <;> ring
  have h2 := mul_le_mul_of_nonneg_left h1 hn.le
  rw [<- e] at h2
  have h3 := mul_le_mul_of_nonneg_left (mass_bound y hy)
    (show (0:Real) <= Nat.totient n by positivity)
  change (Nat.totient n : Real) * harmonicMass s <= _ at h3
  change (n : Real) <= (Nat.totient n : Real) * _
  linarith only [h2,h3]

end
end RoughAP

open Finset Filter
namespace RoughAP
noncomputable section

def wordAP (k n : Nat) (c : Nat -> Bool) : Finset (Prod Nat Nat) :=
  (SProd.sprod (Icc 1 n) (Icc 1 n)).filter (fun p =>
    And (p.1 + (k - 1) * p.2 <= n) (forall i, i < k -> c (p.1 + i * p.2) = c p.1))

def leastAP (k n : Nat) : Nat :=
  sInf {b : Nat | Exists (fun c : Nat -> Bool => (wordAP k n c).card = b)}

def rate (k n : Nat) : Real := (leastAP k n : Real) / (n : Real)^2

def dens (k : Nat) : Real := liminf (rate k) atTop

theorem lower_count (k n : Nat) (c : Nat -> Bool) :
    leastAP k n <= (wordAP k n c).card :=
  Nat.sInf_le (Exists.intro c rfl)

theorem min_exists (k n : Nat) :
    Exists (fun c : Nat -> Bool => (wordAP k n c).card = leastAP k n) := by
  let s := {b : Nat | Exists (fun c : Nat -> Bool => (wordAP k n c).card = b)}
  have h : s.Nonempty :=
    Exists.intro (wordAP k n (fun _ => true)).card (Exists.intro (fun _ => true) rfl)
  exact Nat.sInf_mem h

theorem rate_mem (k n : Nat) : And (0 <= rate k n) (rate k n <= 1) := by
  refine And.intro (by unfold rate; positivity) ?_
  have h := lower_count k n (fun _ => true)
  unfold wordAP at h
  have h' := h.trans (Finset.card_filter_le _ _)
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel] at h'
  by_cases hn : n = 0
  . simp [rate,hn]
  have bound : (leastAP k n : Real) <= (n : Real)^2 := by
    rw [sq]
    exact_mod_cast h'
  unfold rate
  apply le_of_mul_le_mul_right _ (by positivity : (0:Real) < (n : Real)^2)
  field_simp
  <;> exact bound

def roughBand (P N m : Nat) : Finset Nat :=
  (Ioc (N / (2*m)) (N / m)).filter (fun s => Nat.Coprime P s)

theorem in_band {P N m s : Nat} (hm : 0 < m)
    (hs : Membership.mem (roughBand P N m) s) :
    And (N < s*(2*m)) (And (s*m <= N) (Nat.Coprime P s)) := by
  have hh := mem_filter.mp hs
  have hb := mem_Ioc.mp hh.1
  exact And.intro ((Nat.div_lt_iff_lt_mul (by positivity)).mp hb.1)
    (And.intro ((Nat.le_div_iff_mul_le hm).mp hb.2) hh.2)

theorem band_size (P N m : Nat) (hp : 0 < P) (hm : 0 < m) (hN : 8*m*P <= N) :
    N * Nat.totient P <= (8*m*P) * (roughBand P N m).card := by
  let t := N / (4*m*P)
  have h0 : 0 < t := Nat.div_pos (by nlinarith) (by positivity)
  have h1 : t*(4*m*P) <= N := Nat.div_mul_le_self _ _
  have h2 : N < t*(4*m*P) + 4*m*P := Nat.lt_div_mul_add (by positivity)
  have h3 : N <= (8*m*P)*t := by
    nlinarith only [h2,Nat.mul_le_mul_right (4*m*P) (show 1 <= t from h0)]
  let base := N / (2*m)
  let residues := (range P).filter (fun i => Nat.Coprime P i)
  let f : Prod Nat Nat -> Nat := fun z => (base / P + 1 + z.1)*P + z.2
  have hc : (SProd.sprod (range t) residues).card <= (roughBand P N m).card := by
    apply Finset.card_le_card_of_injOn f
    . intro z hz
      have hz' := mem_product.mp hz
      have z1 := mem_range.mp hz'.1
      have z2 := mem_range.mp (mem_filter.mp hz'.2).1
      have hlow : base < (base / P + 1) * P := by
        rw [add_mul,one_mul]
        exact Nat.lt_div_mul_add hp
      have hupper : f z <= base + 2*t*P := by
        unfold f
        have l1 := Nat.mul_le_mul_right P (show z.1 + 1 <= t from z1)
        have l2 := Nat.div_mul_le_self base P
        have l3 := Nat.mul_le_mul_right P (show 1 <= t from h0)
        nlinarith
      apply mem_filter.mpr
      constructor
      . apply mem_Ioc.mpr
        constructor
        . change base < f z
          unfold f
          rw [add_mul (base / P + 1)]
          omega
        . apply (Nat.le_div_iff_mul_le hm).mpr
          have lowu : base*(2*m) <= N := Nat.div_mul_le_self _ _
          nlinarith only [lowu,h1,Nat.mul_le_mul_right m hupper]
      . unfold f
        rw [add_comm, Nat.coprime_add_mul_right_right]
        exact (mem_filter.mp hz'.2).2
    . intro z hz w hw eq
      have hz2 := mem_range.mp (mem_filter.mp (mem_product.mp hz).2).1
      have hw2 := mem_range.mp (mem_filter.mp (mem_product.mp hw).2).1
      unfold f at eq
      have hh : z.1 = w.1 := by
        by_contra h
        rcases lt_or_gt_of_ne h with a | a
        . have l := Nat.mul_le_mul_right P (show z.1+1 <= w.1 from a)
          nlinarith
        . have l := Nat.mul_le_mul_right P (show w.1+1 <= z.1 from a)
          nlinarith
      rw [hh] at eq
      exact Prod.ext hh (Nat.add_left_cancel eq)
  rw [card_product,card_range] at hc
  rw [Nat.totient_eq_card_coprime]
  calc
    _ <= (8*m*P)*t*residues.card := Nat.mul_le_mul_right _ h3
    _ <= _ := by rw [mul_assoc (8*m*P)]; exact Nat.mul_le_mul_left _ hc

end
end RoughAP

open Finset
namespace RoughAP
noncomputable section

abbrev Coord := Prod Nat Nat
abbrev Entry := Sigma (fun _ : Nat => Sigma (fun _ : Nat => Sigma (fun _ : Nat => Coord)))

def smallWord (c : Nat -> Bool) (s x i : Nat) := c (x + (i-1)*s)

def parcels (k r N : Nat) (c : Nat -> Bool) : Finset Entry :=
  (range (r+1)).sigma fun j =>
    (roughBand (Nat.factorial (2^r)) N (2^j)).sigma fun s =>
      (Icc 1 s).sigma (fun x => wordAP k (2^j) (smallWord c s x))

def place (e : Entry) : Coord :=
  (e.2.2.1 + (e.2.2.2.1 - 1)*e.2.1, e.2.2.2.2 * e.2.1)

theorem stepped {x s a d i : Nat} (ha : 1 <= a) :
    x + (a-1)*s + i*(d*s) = x + (a+i*d-1)*s := by
  rw [show a+i*d-1 = a-1+i*d by omega]
  ring

theorem placed {k r N : Nat} {c : Nat -> Bool} :
    Set.MapsTo place (parcels k r N c : Set Entry) (wordAP k N c : Set Coord) := by
  intro v h
  cases v
  rename_i j Q
  cases Q
  rename_i s R
  cases R
  rename_i x U
  cases U
  rename_i a d
  simp only [parcels,mem_coe,mem_sigma,mem_Icc,wordAP,mem_filter,mem_product] at h
  simp only [mem_coe,wordAP,mem_filter,mem_product,mem_Icc,place]
  have hb := h.2.1
  have hx := h.2.2.1.1
  have hxs := h.2.2.1.2
  have ha := h.2.2.2.1.1.1
  have ha' := h.2.2.2.1.1.2
  have hd := h.2.2.2.1.2.1
  have hd' := h.2.2.2.1.2.2
  have hfit := h.2.2.2.2.1
  have hm := h.2.2.2.2.2
  have hn := in_band (by positivity) hb
  have top : forall b : Nat, 1 <= b -> b <= 2^j -> x + (b-1)*s <= N := by
    intro b h1 h2
    have h3 := Nat.mul_le_mul_right s (show b-1+1 <= 2^j by omega)
    rw [add_mul,one_mul] at h3
    exact le_trans (Nat.add_le_add_right hxs _) (by rw [add_comm]; exact h3.trans (by rw [mul_comm]; exact hn.2.1))
  refine And.intro (And.intro (And.intro (by omega) (top a ha ha'))
    (And.intro (Nat.mul_pos hd (by omega)) ?_)) (And.intro ?_ ?_)
  . exact (Nat.mul_le_mul_right s hd').trans (by rw [mul_comm]; exact hn.2.1)
  . rw [stepped ha]
    exact top _ (by omega) hfit
  . intro i hi
    rw [stepped ha]
    exact hm i hi

theorem one_band {j s N P j' : Nat}
    (hb : Membership.mem (roughBand P N (2^j)) s)
    (hb' : Membership.mem (roughBand P N (2^j')) s) : j = j' := by
  have forward : forall a b : Nat, Membership.mem (roughBand P N (2^a)) s ->
      Membership.mem (roughBand P N (2^b)) s -> b <= a := by
    intro a b h g
    by_contra hlt
    have pow : 2 * 2^a <= (2:Nat)^b := by
      rw [mul_comm, <- pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.not_le.mpr (in_band (by positivity) h).1)
      ((Nat.mul_le_mul_left s pow).trans (in_band (by positivity) g).2.1)
  exact Nat.le_antisymm (forward _ _ hb' hb) (forward _ _ hb hb')

theorem unique_place {k r N : Nat} {c : Nat -> Bool} :
    Set.InjOn place (parcels k r N c : Set Entry) := by
  intro v h w g eq
  cases v
  rename_i j Q
  cases Q
  rename_i s R
  cases R
  rename_i x U
  cases U
  rename_i a d
  cases w
  rename_i l Q
  cases Q
  rename_i t R
  cases R
  rename_i y U
  cases U
  rename_i b e
  simp only [parcels,mem_coe,mem_sigma,mem_range,mem_Icc,wordAP,mem_filter,
    mem_product,place,Prod.mk.injEq] at h g eq
  have hj := h.1
  have hb := h.2.1
  have hx := h.2.2.1.1
  have hxs := h.2.2.1.2
  have ha := h.2.2.2.1.1.1
  have hd := h.2.2.2.1.2.1
  have hd' := h.2.2.2.1.2.2
  have hl := g.1
  have hc := g.2.1
  have hy := g.2.2.1.1
  have hyt := g.2.2.1.2
  have hb1 := g.2.2.2.1.1.1
  have he := g.2.2.2.1.2.1
  have he' := g.2.2.2.1.2.2
  have h1 := in_band (by positivity) hb
  have h2 := in_band (by positivity) hc
  have se := Nat.Coprime.of_dvd_right
    (Nat.dvd_factorial he (he'.trans (Nat.pow_le_pow_right (by decide) (by omega)))) h1.2.2.symm
  have td := Nat.Coprime.of_dvd_right
    (Nat.dvd_factorial hd (hd'.trans (Nat.pow_le_pow_right (by decide) (by omega)))) h2.2.2.symm
  have st : s = t := Nat.dvd_antisymm
    (se.dvd_of_dvd_mul_left (by rw [<- eq.2]; exact dvd_mul_left _ _))
    (td.dvd_of_dvd_mul_left (by rw [eq.2]; exact dvd_mul_left _ _))
  subst t
  have jl := one_band hb hc
  subst l
  have de : d = e := Nat.eq_of_mul_eq_mul_right (by omega : 0 < s) eq.2
  subst e
  have hxy := eq.1
  have ab : a-1 = b-1 := by
    by_contra h
    rcases lt_or_gt_of_ne h with lt | gt
    . have le := Nat.mul_le_mul_right s (show a-1+1 <= b-1 from lt)
      rw [add_mul,one_mul] at le
      omega
    . have le := Nat.mul_le_mul_right s (show b-1+1 <= a-1 from gt)
      rw [add_mul,one_mul] at le
      omega
  have : a = b := by omega
  subst b
  have : x = y := by omega
  subst y
  rfl

theorem packing (k r N : Nat) (c : Nat -> Bool) :
    (range (r+1)).sum (fun j =>
      (roughBand (Nat.factorial (2^r)) N (2^j)).sum (fun s =>
      s * leastAP k (2^j))) <= (wordAP k N c).card := by
  apply le_trans _ (Finset.card_le_card_of_injOn place (placed (r := r)) unique_place)
  unfold parcels
  rw [card_sigma]
  apply sum_le_sum
  intro j hj
  rw [card_sigma]
  apply sum_le_sum
  intro s hs
  rw [card_sigma]
  calc
    _ = (Icc 1 s).sum (fun _ => leastAP k (2^j)) := by
      rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul]
    _ <= _ := Finset.sum_le_sum (fun x hx => lower_count _ _ _)

end
end RoughAP

open Finset Filter
namespace RoughAP
noncomputable section

theorem band_lower (k N m P : Nat) (hm : 0 < m) (hp : 0 < P) (hN : 8*m*P <= N) :
    (N : Real)^2 * (Nat.totient P : Real) * rate k m <=
    16 * (P : Real) * (((roughBand P N m).sum (fun s => s * leastAP k m) : Nat) : Real) := by
  have hh := band_size P N m hp hm hN
  have hs : (roughBand P N m).card * N <=
      (roughBand P N m).sum (fun s => s) * (2*m) := by
    rw [Finset.sum_mul]
    have eq : (roughBand P N m).sum (fun _ => N) = (roughBand P N m).card * N := by
      rw [sum_const,smul_eq_mul]
    rw [<- eq]
    exact sum_le_sum (fun s h => (in_band hm h).1.le)
  have h : N^2 * Nat.totient P <= 16 * P * (roughBand P N m).sum (fun s => s) * m^2 := by
    nlinarith only [Nat.mul_le_mul_left N hh,Nat.mul_le_mul_left (8*m*P) hs]
  have h' := Nat.mul_le_mul_right (leastAP k m) h
  have cr : (N : Real)^2 * Nat.totient P * leastAP k m <=
      16 * (P : Real) * ((roughBand P N m).sum (fun s => s) : Nat) * (m : Real)^2 *
      leastAP k m := by exact_mod_cast h'
  rw [<- Finset.sum_mul, Nat.cast_mul]
  unfold rate
  field_simp
  <;> linarith only [cr]

theorem den_lower (k : Nat) : 0 <= dens k := by
  apply Filter.le_liminf_of_le
    (Filter.isCoboundedUnder_ge_of_le atTop (f := rate k) (x := 1) (fun i => (rate_mem k i).2))
  exact Eventually.of_forall (fun i => (rate_mem k i).1)

theorem sieve_budget (r : Nat) :
    (Nat.factorial (2^r) : Real) <=
    (Nat.totient (Nat.factorial (2^r)) : Real) * (20 * ((r:Real)+1)) := by
  by_cases h : r = 0
  . subst r
    norm_num
  have y : 1 < (2:Nat)^r := Nat.one_lt_two_pow h
  have h1 := sieve_mass (2^r) y
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h1
  apply le_trans h1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:Real) < 2)
  nlinarith [show (0:Real) <= r by positivity]

theorem finite_average (k r N : Nat) (hN : 8*2^r*Nat.factorial (2^r) <= N) :
    (range (r+1)).sum (fun j => rate k (2^j)) <= 320*((r:Real)+1)*rate k N := by
  let P := Nat.factorial (2^r)
  have hp : 0 < P := Nat.factorial_pos _
  have hn : 0 < N := lt_of_lt_of_le (by change 0 < 8*2^r*P; positivity) hN
  have ht : 0 < (Nat.totient P : Real) := by exact_mod_cast Nat.totient_pos.mpr hp
  obtain hmin := min_exists k N
  let c := hmin.choose
  have hc : (wordAP k N c).card = leastAP k N := hmin.choose_spec
  let a := fun j : Nat => (roughBand P N (2^j)).sum (fun s => s * leastAP k (2^j))
  have hcnt : (range (r+1)).sum a <= leastAP k N := (packing k r N c).trans hc.le
  have hcount : (range (r+1)).sum (fun j => (a j : Real)) <= (leastAP k N : Real) := by
    exact_mod_cast hcnt
  have hpack : (N : Real)^2 * Nat.totient P * (range (r+1)).sum (fun j => rate k (2^j)) <=
      16 * (P : Real) * (leastAP k N : Real) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hcount (by positivity))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro j hj
    have jr := mem_range.mp hj
    apply band_lower k N (2^j) P (by positivity) hp
    apply le_trans _ hN
    exact Nat.mul_le_mul_right P (Nat.mul_le_mul_left 8
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have hp' : (P : Real) <= (Nat.totient P : Real) * (20 * ((r:Real)+1)) :=
    sieve_budget r
  have hmain := hpack.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp' (by norm_num : (0:Real) <= 16)) (Nat.cast_nonneg _))
  unfold rate at *
  field_simp
  apply le_of_mul_le_mul_left _ ht
  linarith only [hmain]

theorem all_average (k r : Nat) :
    (range (r+1)).sum (fun j => rate k (2^j)) <= 320*((r:Real)+1)*dens k := by
  let X := (range (r+1)).sum (fun j => rate k (2^j))
  let A := 320*((r:Real)+1)
  have ha : 0 < A := by unfold A; positivity
  have q : X / A <= dens k := by
    apply Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le atTop
      (f := rate k) (x := 1) (fun i => (rate_mem k i).2))
    filter_upwards [eventually_ge_atTop (8*2^r*Nat.factorial (2^r))] with n hn
    have h : X <= A * rate k n := finite_average k r n hn
    field_simp
    <;> linarith
  have h := mul_le_mul_of_nonneg_left q ha.le
  have e : A * (X/A) = X := by field_simp
  rw [e] at h
  exact h

end
end RoughAP

open Finset Filter
namespace RoughAP
noncomputable section

def letter {n : Nat} (w : Fin n -> Bool) (i : Nat) : Bool :=
  if h : i-1 < n then w (Fin.mk (i-1) h) else false

def weight (k n : Nat) (w : Fin n -> Bool) : Real :=
  (SProd.sprod (Icc 1 n) (Icc 1 n)).prod (fun p =>
    if And (p.1 + (k-1)*p.2 <= n)
       (forall i, i < k -> letter w (p.1 + i*p.2) = letter w p.1)
    then (1/2 : Real) else 1)

def partitionAP (k n : Nat) : Real :=
  (univ : Finset (Fin n -> Bool)).sum (weight k n)

def deficit (k n : Nat) : Real :=
  max 0 (-Real.log (partitionAP k n) / Real.log 2) / (n : Real)^2

def seriesAvg (k r : Nat) : Real :=
  (range (r+1)).sum (fun j => deficit k (2^j)) / ((r:Real)+1)

theorem weight_value (k n : Nat) (w : Fin n -> Bool) :
    weight k n w = (1/2 : Real)^(wordAP k n (letter w)).card := by
  unfold weight wordAP
  rw [<- Finset.prod_filter]
  exact Finset.prod_const _

theorem same_word (k n : Nat) (c : Nat -> Bool) :
    wordAP k n (letter (fun i : Fin n => c (i.val+1))) = wordAP k n c := by
  have eq : forall a : Nat, 1 <= a -> a <= n ->
      letter (fun i : Fin n => c (i.val+1)) a = c a := by
    intro a h1 h2
    unfold letter
    rw [dif_pos (by omega : a-1 < n)]
    change c (a-1+1) = _
    rw [Nat.sub_add_cancel h1]
  unfold wordAP
  apply Finset.filter_congr
  intro p hp
  have ha := mem_Icc.mp (mem_product.mp hp).1
  rw [eq p.1 ha.1 ha.2]
  apply and_congr_right
  intro h
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have le := Nat.mul_le_mul_right p.2 (show i <= k-1 by omega)
  rw [eq (p.1+i*p.2) (by omega) (by omega)]

theorem partition_bounds (k n : Nat) :
    And ((1/2:Real)^leastAP k n <= partitionAP k n)
      (partitionAP k n <= (2:Real)^n * (1/2:Real)^leastAP k n) := by
  unfold partitionAP
  constructor
  . have hmin := min_exists k n
    let c := hmin.choose
    let w : Fin n -> Bool := fun i => c (i.val+1)
    have h : weight k n w = (1/2:Real)^leastAP k n := by
      rw [weight_value, same_word, hmin.choose_spec]
    rw [<- h]
    exact Finset.single_le_sum
      (fun i _ => by rw [weight_value]; positivity) (mem_univ w)
  . apply le_trans (b := (univ : Finset (Fin n -> Bool)).sum
        (fun _ => (1/2:Real)^leastAP k n))
    . apply sum_le_sum
      intro w hw
      rw [weight_value]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (lower_count _ _ _)
    . rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul]
      simp

theorem loss_range (k n : Nat) :
    And ((leastAP k n : Real) - n <= max 0 (-Real.log (partitionAP k n) / Real.log 2))
      (max 0 (-Real.log (partitionAP k n) / Real.log 2) <= (leastAP k n : Real)) := by
  have z := partition_bounds k n
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : (0:Real) < (1/2:Real)^leastAP k n := by positivity
  have h1 := Real.log_le_log hpos z.1
  have h2 := Real.log_le_log (hpos.trans_le z.1) z.2
  rw [Real.log_mul (by positivity) hpos.ne', Real.log_pow, Real.log_pow,
      Real.log_div (by norm_num) (by norm_num), Real.log_one] at h2
  rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one] at h1
  constructor
  . apply le_max_of_le_right
    field_simp
    <;> linarith
  . apply max_le (by positivity)
    field_simp
    <;> linarith

theorem deficit_range (k n : Nat) (hn : 0 < n) :
    And (rate k n - 1/(n:Real) <= deficit k n) (deficit k n <= rate k n) := by
  have h := loss_range k n
  unfold rate deficit
  constructor
  . field_simp
    <;> simpa only [neg_div] using h.1
  . exact div_le_div_of_nonneg_right h.2 (by positivity)

theorem avg_upper (k r : Nat) : seriesAvg k r <= 320 * dens k := by
  have h := all_average k r
  have le : (range (r+1)).sum (fun j => deficit k (2^j)) <=
      320*((r:Real)+1)*dens k :=
    le_trans (sum_le_sum (fun j _ => (deficit_range k (2^j) (by positivity)).2)) h
  unfold seriesAvg
  field_simp
  <;> linarith only [le]

end
end RoughAP

open Finset Filter Asymptotics
namespace RoughAP
noncomputable section

def level (k : Nat) : Nat -> Real
  | 0 => 0
  | r+1 => level k r + max 0 (seriesAvg k r - level k r) / 2

def gain (k r : Nat) := max 0 (seriesAvg k r - level k r) / 2

def estimate (k : Nat) := tsum (gain k)

theorem gain_nn (k r : Nat) : 0 <= gain k r :=
  div_nonneg (le_max_left _ _) (by norm_num)

theorem level_sum (k r : Nat) : (range r).sum (gain k) = level k r := by
  induction r with
  | zero => simp [level]
  | succ r ih => rw [sum_range_succ,ih]; rfl

theorem level_le (k r : Nat) : level k r <= 320 * dens k := by
  induction r with
  | zero =>
    rw [level]
    exact mul_nonneg (by norm_num) (den_lower k)
  | succ r ih =>
    rw [level]
    rcases le_total (seriesAvg k r - level k r) 0 with h | h
    . rw [max_eq_left h]
      linarith
    . rw [max_eq_right h]
      linarith [avg_upper k r]

theorem sums (k : Nat) : Summable (gain k) := by
  apply summable_of_sum_le (c := 320 * dens k) (fun r => gain_nn k r)
  intro u
  let r := u.sup id + 1
  have sub : forall {i}, Membership.mem u i -> Membership.mem (range r) i := by
    intro i hi
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (t := range r) (fun {_} hi => sub hi) (fun i _ _ => gain_nn k i))
  rw [level_sum]
  exact level_le k r

theorem tendsto_level (k : Nat) : Tendsto (level k) atTop (nhds (estimate k)) := by
  simpa only [level_sum, estimate] using (sums k).tendsto_sum_tsum_nat

theorem eventual_deficit (k : Nat) {x : Real} (hx : x < dens k) :
    Filter.Eventually (fun j : Nat => x <= deficit k (2^j)) atTop := by
  let z := (x + dens k) / 2
  have xz : x < z := by unfold z; linarith
  have zd : z < liminf (rate k) atTop := by
    change z < dens k
    unfold z
    linarith
  have hr := Filter.eventually_lt_of_lt_liminf zd
    (Filter.isBoundedUnder_of_eventually_ge
      (Eventually.of_forall (fun n => (rate_mem k n).1)))
  have tp : Tendsto (fun j : Nat => (2:Nat)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have ep : Tendsto (fun j : Nat => (1:Real) / ((2:Nat)^j : Nat)) atTop (nhds 0) := by
    simp only [one_div]
    exact (tendsto_natCast_atTop_atTop (R := Real) |>.comp tp).inv_tendsto_atTop
  filter_upwards [tp.eventually hr,ep.eventually (gt_mem_nhds (by linarith : 0 < z-x))]
    with j h g
  have a := (deficit_range k (2^j) (by positivity)).1
  change z < rate k (2^j) at h
  change (1:Real) / ((2:Nat)^j : Nat) < z-x at g
  linarith

theorem eventual_avg (k : Nat) {x : Real} (hx : x < dens k) :
    Filter.Eventually (fun r : Nat => x <= seriesAvg k r) atTop := by
  obtain hz := exists_between hx
  let z := hz.choose
  have xz : x < z := hz.choose_spec.1
  have zd : z < dens k := hz.choose_spec.2
  have he := eventually_atTop.1 (eventual_deficit k zd)
  let J := he.choose
  let a := fun j : Nat => deficit k (2^j)
  let C := (range J).sum a
  have pos : 0 < z-x := by linarith
  have big := exists_nat_gt ((J*z-C)/(z-x))
  let U := big.choose
  have hu : (J*z-C)/(z-x) < (U:Real) := big.choose_spec
  field_simp at hu
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop U] with r hr hr'
  have hru : (U:Real) <= r := by exact_mod_cast hr'
  obtain ex := Nat.exists_eq_add_of_le (show J <= r+1 by omega)
  let t := ex.choose
  have et : r+1 = J+t := ex.choose_spec
  have et' : (r:Real)+1 = (J:Real)+t := by exact_mod_cast et
  have lo : (t:Real)*z <= (range t).sum (fun i => a (J+i)) := by
    have eq : (range t).sum (fun _ => z) = (t:Real)*z := by
      rw [sum_const,card_range,nsmul_eq_mul]
    rw [<- eq]
    apply sum_le_sum
    intro i hi
    exact he.choose_spec (J+i) (Nat.le_add_right _ _)
  have hb : x*((r:Real)+1) <= (range (r+1)).sum a := by
    rw [et,sum_range_add]
    change _ <= C + _
    have hu' := mul_le_mul_of_nonneg_right hru pos.le
    have hzt := congrArg (fun w : Real => w*z) et'
    linarith
  unfold seriesAvg
  field_simp
  <;> exact hb

theorem formula_lower (k : Nat) : dens k <= estimate k := by
  apply le_of_not_gt
  intro h
  obtain hx := exists_between h
  let x := hx.choose
  have ex : estimate k < x := hx.choose_spec.1
  have xd : x < dens k := hx.choose_spec.2
  have t := tendsto_level k
  have t' : Tendsto (fun n => level k (n+1)) atTop (nhds (estimate k)) :=
    t.comp (tendsto_add_atTop_nat 1)
  have hbound : x <= estimate k :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds (x := x))
      (show Tendsto (fun n => 2*level k (n+1)-level k n) atTop (nhds (estimate k)) by
        have ht := ((t'.const_mul 2).sub t)
        rw [show 2*estimate k - estimate k = estimate k by ring] at ht
        exact ht)
      (by
        filter_upwards [eventual_avg k xd] with n hn
        rw [level]
        linarith [le_max_right (0:Real) (seriesAvg k n - level k n)])
  exact (not_le.mpr ex) hbound

theorem formula_upper (k : Nat) : estimate k <= 320 * dens k :=
  le_of_tendsto (tendsto_level k) (Eventually.of_forall (level_le k))

theorem order_estimate : Asymptotics.IsTheta atTop dens estimate := by
  constructor
  . apply Asymptotics.isBigO_iff.mpr
    refine Exists.intro 1 (Eventually.of_forall ?_)
    intro k
    rw [Real.norm_of_nonneg (den_lower k),Real.norm_of_nonneg
      ((den_lower k).trans (formula_lower k)),one_mul]
    exact formula_lower k
  . apply Asymptotics.isBigO_iff.mpr
    refine Exists.intro 320 (Eventually.of_forall ?_)
    intro k
    rw [Real.norm_of_nonneg ((den_lower k).trans (formula_lower k)),
      Real.norm_of_nonneg (den_lower k)]
    exact formula_upper k

end
end RoughAP

noncomputable def OMA.answer : Nat -> Real := RoughAP.estimate

theorem OMA.solution : Erdos1186.erdos_1186.answer = OMA.answer → type_of% @Erdos1186.erdos_1186 := by
  intro h
  rw [h]
  exact RoughAP.order_estimate
