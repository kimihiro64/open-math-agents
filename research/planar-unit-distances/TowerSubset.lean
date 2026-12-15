import TowerCatalog

/-! Index arithmetic for discarding the 29-window and lifting every
remaining pair to exactly three different pairs, preserving the labels. -/

namespace OddLayers
open UnitDistance.Sqrt241 UnitDistance.RelativeIdealCosets
open NumberField IsDedekindDomain
set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev towerDrop {S : Type} (v : S -> Fin 5) := {s // Not (v s = 3)}

theorem towerLabel_card_prod {S : Type} [Fintype S] (v : S -> Fin 5) (a : Fin 5) :
    Fintype.card {p : Prod (towerDrop v) (Fin 3) // v p.1.1 = a} =
      Fintype.card {s : towerDrop v // v s.1 = a} * 3 := by
  let e : Equiv {p : Prod (towerDrop v) (Fin 3) // v p.1.1 = a}
      (Prod {s : towerDrop v // v s.1 = a} (Fin 3)) :=
    { toFun := fun p => (Subtype.mk p.1.1 p.2,p.1.2)
      invFun := fun p => Subtype.mk (p.1.1,p.2) p.1.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin]

theorem towerLabel_card_drop {S : Type} [Fintype S] (v : S -> Fin 5) (a : Fin 5)
    (ha : Not (a = 3)) :
    Fintype.card {s : towerDrop v // v s.1 = a} = Fintype.card {s // v s = a} := by
  let e : Equiv {s : towerDrop v // v s.1 = a} {s // v s = a} :=
    { toFun := fun s => Subtype.mk s.1.1 s.2
      invFun := fun s => Subtype.mk (Subtype.mk s.1 (fun h => ha (s.2.symm.trans h))) s.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_congr e

theorem towerLabel_card_zero {S : Type} [Fintype S] (v : S -> Fin 5) :
    Fintype.card {s : towerDrop v // v s.1 = 3} = 0 := by
  let : IsEmpty {s : towerDrop v // v s.1 = 3} := IsEmpty.mk (fun s => s.1.2 s.2)
  exact Fintype.card_eq_zero

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] {c : AlgEquiv F K K}

theorem tower_omit_counts (C : tower_prime_catalog c 1) (a : Fin 5) :
    (Fintype.card {p : Prod (towerDrop C.label) (Fin 3) // C.label p.1.1 = a} : Real) *
      ((Witness.ramification a : Real)*Witness.residueDegree a) =
        if a = 3 then 0 else 3*(Module.finrank Rat F : Real) := by
  rw [towerLabel_card_prod]
  by_cases h : a = 3
  . subst a
    rw [towerLabel_card_zero]
    norm_num
  . rw [towerLabel_card_drop _ _ h,ite_eq_right h,Nat.cast_mul,Nat.cast_ofNat]
    have hh := C.count a
    rw [ite_eq_right h] at hh
    rw [<- hh]
    ring

noncomputable def towerOmit (C : tower_prime_catalog c 1) :
    PrimePairFamily c (towerDrop C.label) where
  prime := fun s => C.P.prime (s.1.1,s.2)
  partner := fun s => C.P.partner s.1
  distinct := by
    intro x y he
    have h := C.P.distinct he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (@Prod.snd C.S Bool) h)

theorem tower_omit_lies (C : tower_prime_catalog c 1) (s : towerDrop C.label) :
    exists p : Nat, And p.Prime
      (And (Or (p = 2) (Or (p = 3) (Or (p = 5) (Or (p = 41) (p = 241)))))
        (((towerOmit C).prime (s,false)).asIdeal.LiesOver (Ideal.span {(p : Int)}))) :=
  tower_window_lies _ _ (C.norm s.1) s.2

#print axioms tower_omit_counts
#print axioms towerOmit
#print axioms tower_omit_lies
end OddLayers
