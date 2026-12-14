import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9

-- Credit: @kimihiro64
/-!
# A partition by the colours at 120, 114 and 126

The positions lie on the same progression of step six. Take the first red
position in the displayed order, or the case that all three are blue.
The four independent propagation trees cover 282356 prefix leaves. Each
child keeps the initial constraints of Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H1.R9.H2.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H2_R1

def H1 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=false→c 129=false→c 87=false→c 81=true→c 120=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H2 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=false→c 129=false→c 87=false→c 81=true→c 120=false→c 114=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H3 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=false→c 129=false→c 87=false→c 81=true→c 120=false→c 114=false→c 126=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H4 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=false→c 129=false→c 87=false→c 81=true→c 120=false→c 114=false→c 126=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9.H2 := by
  intro p q r s c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 noRed noBlue
  cases h120 : c 120 with
  | true => exact p c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h120 noRed noBlue
  | false =>
    cases h114 : c 114 with
    | true => exact q c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h120 h114 noRed noBlue
    | false =>
      cases h126 : c 126 with
      | true => exact r c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h120 h114 h126 noRed noBlue
      | false => exact s c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h120 h114 h126 noRed noBlue

end OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H2_R1
