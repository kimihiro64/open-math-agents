import FieldInput

/-! Connect the six allocation sizes to the actual spaces of complex
places and conjugate prime pairs on one arithmetic level. -/

namespace OddLayers
open Real NumberField InfinitePlace UnitDistance.Sqrt241 UnitDistance.RelativeUnits
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {D : Nat} {r : Real}

noncomputable def level_multiplicities (A : arithmetic_level D r) : Fin 6 -> Nat :=
  let m := fun i : Fin 5 => Fintype.card {s // A.primes.label s = i}
  ![nrComplexPlaces A.F,m 0,m 1,m 2,m 3,m 4]

noncomputable def level_block_counts (A : arithmetic_level D r) {u : Real} (hu : u = r/4) :
    block_counts (D : Real) (signatureRatio A.F) u := by
  refine block_counts.mk (level_multiplicities A) ?_ ?_ ?_ ?_ ?_ ?_
  . change (nrComplexPlaces A.F : Real) = signatureRatio A.F * (D : Real)
    have hp := degree_pos_real (F := A.F)
    unfold signatureRatio
    rw [A.deg] at hp
    rw [A.deg]
    field_simp
  . have h := A.primes.count 0
    rw [A.deg] at h
    norm_num [Witness.ramification,Witness.residueDegree] at h
    norm_num [level_multiplicities]
    <;> linarith only [h]
  . have h := A.primes.count 1
    rw [A.deg] at h
    norm_num [Witness.ramification,Witness.residueDegree] at h
    norm_num [level_multiplicities]
    <;> linarith only [h]
  . have h := A.primes.count 2
    rw [A.deg] at h
    norm_num [Witness.ramification,Witness.residueDegree] at h
    norm_num [level_multiplicities]
    <;> linarith only [h]
  . have h := A.primes.count 3
    rw [A.deg] at h
    norm_num [Witness.ramification,Witness.residueDegree] at h
    norm_num [level_multiplicities,hu]
    <;> linarith only [h]
  . have h := A.primes.count 4
    rw [A.deg] at h
    norm_num [Witness.ramification,Witness.residueDegree] at h
    norm_num [level_multiplicities]
    <;> linarith only [h]

def arithmetic_level_emission {u L U : Real} (w : cost_band u L U)
    (A : arithmetic_level D r) : Prop :=
  let t := signatureRatio A.F
  forall a b c : Fin 6 -> Nat, (forall i, a i+b i+c i = level_multiplicities A i) ->
    8*(D : Real) < (w.H.abs_metric D 0).actual a b c ->
    exists P Q : Finset Complex,
      And ((P.card : Real) + Q.card <=
        4 * exp ((w.X.abs_metric D (real_point_base t)).actual a b c +
          disc_slack*D + (D : Real)/160000))
        (exp ((w.Z.abs_metric D (real_edge_base t)).actual a b c +
           3/2*disc_slack*D - 2*(D : Real)/160000)/4 <= (ordered_unit_pairs P Q : Real))

theorem lattice_bound_implies_graph {u L U : Real} (w : cost_band u L U)
    (A : arithmetic_level D r) (hu : u = r/4) (h : arithmetic_level_emission w A) :
    family_discriminant_graphs w disc_slack (D : Real) :=
  Exists.intro (signatureRatio A.F) (Exists.intro (level_block_counts A hu)
    (And.intro A.signature (And.intro (signatureRatio_le_half (F := A.F)) h)))

#print axioms level_block_counts
#print axioms lattice_bound_implies_graph
end OddLayers
