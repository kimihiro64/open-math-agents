import CubicReduction
import Mathlib.NumberTheory.RamificationInertia.Galois

/-! The orbit of the transformed generator in the ring of integers.
The residue argument gives trivial inertia at every prime and
trivial stabilizer at each selected prime. -/

namespace OddLayers
open NumberField
open scoped Pointwise
set_option autoImplicit false
set_option maxHeartbeats 1800000

structure cubic_orbit_data (K L : Type) [Field K] [Field L] [Algebra K L] where
  hd : Module.finrank K L = 3
  t : RingOfIntegers L
  orbit : forall f : AlgEquiv K L L, Not (f = 1) ->
    let y := HSMul.hSMul f t
    let z := HSMul.hSMul f y
    And (t+y+z = 1) (And (t*y+y*z+z*t = 40) (t*y*z = 528))

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

omit [NumberField K] in
theorem cubic_ideal_data (hd : Module.finrank K L = 3) (r : L)
    (hr : r^3 + 27*r + 82 = 0)
    (hfix : forall f : AlgEquiv K L L, f r = r -> f = 1) :
    Nonempty (cubic_orbit_data K L) := by
  refine Exists.elim (integral_orbit_generator r hr hfix) ?_
  intro x hx
  let t : RingOfIntegers L := Subtype.mk x hx.1
  refine Nonempty.intro (cubic_orbit_data.mk hd t ?_)
  intro f hf
  have ho := nontrivial_cubic_orbit hd x hx.2.1 hx.2.2 f hf
  let j := algebraMap (RingOfIntegers L) L
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hx0 : j t = x := rfl
  have hx1 : j (HSMul.hSMul f t) = f x := rfl
  have hx2 : j (HSMul.hSMul f (HSMul.hSMul f t)) = f (f x) := rfl
  refine And.intro (hj ?_) (And.intro (hj ?_) (hj ?_))
  . simpa only [map_add, hx0, hx1, hx2, map_one] using ho.1
  . simpa only [map_add, map_mul, hx0, hx1, hx2, map_ofNat] using ho.2.1
  . simpa only [map_mul, hx0, hx1, hx2, map_ofNat] using ho.2.2

variable (D : cubic_orbit_data K L) (P : Ideal (RingOfIntegers L)) [P.IsPrime]

include D in
omit [NumberField K] [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
theorem cubic_ideal_inertia :
    Ideal.inertia (AlgEquiv K L L) P = Bot.bot := by
  refine (Subgroup.eq_bot_iff_forall _).mpr ?_
  intro f hf
  by_contra h
  let m := Ideal.Quotient.mk P
  let x := D.t
  let y := HSMul.hSMul f x
  let z := HSMul.hSMul f y
  have ho := D.orbit f h
  refine orbit_not_constant (m x) (m y) (m z) ?_ ?_ ?_ ?_ ?_
  . simpa only [map_add, map_one] using congrArg m ho.1
  . simpa only [map_add, map_mul, map_ofNat] using congrArg m ho.2.1
  . simpa only [map_mul, map_ofNat] using congrArg m ho.2.2
  . exact (Ideal.Quotient.eq.mpr (Ideal.mem_inertia.mp hf x)).symm
  . exact (Ideal.Quotient.eq.mpr (Ideal.mem_inertia.mp hf y)).symm

include D in
omit [NumberField K] [NumberField L] in
theorem cubic_ideal_stabilizer (p : Nat)
    [CharP (HasQuotient.Quotient (RingOfIntegers L) P) p]
    (hs : Or (p = 2) (Or (p = 3) (Or (p = 5) (Or (p = 41) (p = 241))))) :
    MulAction.stabilizer (AlgEquiv K L L) P = Bot.bot := by
  refine (Subgroup.eq_bot_iff_forall _).mpr ?_
  intro f hf
  by_contra h
  let m := Ideal.Quotient.mk P
  let x := D.t
  let y := HSMul.hSMul f x
  let z := HSMul.hSMul f y
  have ho := D.orbit f h
  refine Exists.elim (selected_reduction_root
    (R := HasQuotient.Quotient (RingOfIntegers L) P) p hs) ?_
  intro a ha
  have step : forall w : RingOfIntegers L, (a : HasQuotient.Quotient (RingOfIntegers L) P) =
      m w -> (a : HasQuotient.Quotient (RingOfIntegers L) P) = m (HSMul.hSMul f w) := by
    intro w hw
    rw [<- map_natCast m] at hw
    rw [<- map_natCast m]
    have hh := Ideal.smul_mem_pointwise_smul f _ P (Ideal.Quotient.eq.mp hw)
    rw [MulAction.mem_stabilizer_iff.mp hf, smul_sub] at hh
    have hn : HSMul.hSMul f (a : RingOfIntegers L) = a :=
      map_natCast (MulSemiringAction.toRingHom _ (RingOfIntegers L) f) a
    rw [hn] at hh
    exact Ideal.Quotient.eq.mpr hh
  have hcycle : HSMul.hSMul f z = x := by
    have hp := pow_card_eq_one' (x := f)
    rw [IsGalois.card_aut_eq_finrank, D.hd] at hp
    have hc := congrArg (fun g : AlgEquiv K L L => HSMul.hSMul g x) hp
    simpa only [pow_succ, pow_zero, one_mul, mul_smul, one_smul] using hc
  refine orbit_not_stable (m x) (m y) (m z) ?_ ?_ ?_ _ ha (step x) (step y) ?_
  . simpa only [map_add, map_one] using congrArg m ho.1
  . simpa only [map_add, map_mul, map_ofNat] using congrArg m ho.2.1
  . simpa only [map_mul, map_ofNat] using congrArg m ho.2.2
  . simpa only [hcycle] using step z

#print axioms cubic_ideal_data
#print axioms cubic_ideal_inertia
#print axioms cubic_ideal_stabilizer

end OddLayers
