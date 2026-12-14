import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9

-- Credit: @kimihiro64
/-!
# Five cases along the progression through 105 with common difference six

Split at the first red position in the order 75, 135, 69, 141, or take all
four blue. H1 combines the first and last alternatives to balance the proof
sizes. The five trees together have 559928 prefix leaves.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R1

def H1 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=false→c 129=false→c 87=false→c 81=false→c 75=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False) ∧
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=false→c 129=false→c 87=false→c 81=false→c 75=false→c 135=false→c 69=false→c 141=false→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H2 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=false→c 129=false→c 87=false→c 81=false→c 75=false→c 135=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H3 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=false→c 129=false→c 87=false→c 81=false→c 75=false→c 135=false→c 69=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

def H4 : Prop :=
  (∀ c : ℕ → Bool,c 102=false→c 113=false→c 104=true→c 117=false→c 105=false→c 93=false→c 111=false→c 123=false→c 99=false→c 129=false→c 87=false→c 81=false→c 75=false→c 135=false→c 69=false→c 141=true→(∀ a d : ℕ,0<d→a+2*d<216→¬∀ t≤2,c (a+t*d)=true)→(∀ a d : ℕ,0<d→a+14*d<216→¬∀ t≤14,c (a+t*d)=false)→False)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9.H1 := by
  intro p q r s c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 noRed noBlue
  cases h75 : c 75 with
  | true => exact p.1 c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h75 noRed noBlue
  | false =>
    cases h135 : c 135 with
    | true => exact q c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h75 h135 noRed noBlue
    | false =>
      cases h69 : c 69 with
      | true => exact r c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h75 h135 h69 noRed noBlue
      | false =>
        cases h141 : c 141 with
        | true => exact s c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h75 h135 h69 h141 noRed noBlue
        | false => exact p.2 c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h75 h135 h69 h141 noRed noBlue

end OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R1
