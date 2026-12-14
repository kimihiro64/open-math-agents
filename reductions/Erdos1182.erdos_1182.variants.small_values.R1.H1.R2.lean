import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1

/-!
# Sparse triangle-goodness thresholds by order

Credit: @kimihiro64. This separates the first three nontrivial
ranges in Table 2 of Brandt, Brinkmann and Harmuth (1998).
The first three files prove exact values. Each one includes the
upper witnesses, the sparse placement proof and a check of all
required triangle-free host complements for its own orders.
The last four orders are left together as H4.
-/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2

def H1 : Prop :=
  Erdos1182.F 3 ≤ 2 ∧ Erdos1182.F 4 = 5 ∧ Erdos1182.F 5 = 7 ∧ Erdos1182.F 6 = 8

def H2 : Prop := Erdos1182.F 7 = 11

def H3 : Prop := Erdos1182.F 8 = 11

def H4 : Prop :=
  Erdos1182.F 9 = 16 ∧ Erdos1182.F 10 = 18 ∧ Erdos1182.F 11 = 23 ∧ Erdos1182.F 12 = 23

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1.H1 := by
  rintro ⟨a,b,c,d⟩ e f g
  exact ⟨a,b,c,d,e,f,g⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2
