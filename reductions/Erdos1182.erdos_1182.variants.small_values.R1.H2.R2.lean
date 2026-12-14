import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1

/-!
# Largest connected triangle-good graphs by order

Credit: @kimihiro64. This is the dense column of Table 2 in
Brandt, Brinkmann and Harmuth (1998). The first three steps give
the exact values from order three through eight. Each compares a
connected example with an obstruction at one additional edge.
Orders nine through twelve are grouped in H4.
-/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2

def H1 : Prop :=
  Erdos1182.f 3 = 2 ∧ Erdos1182.f 4 = 5 ∧ Erdos1182.f 5 = 8 ∧ Erdos1182.f 6 = 12

def H2 : Prop := Erdos1182.f 7 = 16

def H3 : Prop := Erdos1182.f 8 = 20

def H4 : Prop :=
  Erdos1182.f 9 = 27 ∧ Erdos1182.f 10 = 33 ∧ Erdos1182.f 11 = 41 ∧ Erdos1182.f 12 = 49

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1.H2 := by
  rintro ⟨a,b,c,d⟩ e f g
  exact ⟨a,b,c,d,e,f,g⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2
