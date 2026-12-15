import LogCertificate
import RealEndpoint

/-! Joint logarithmic constant for all four endpoints. Certify the
ratio after taking its fourth power. This requires no decimal value
for the field discriminant or for the logarithm of pi as input. -/

namespace OddLayers
open Real BinaryLog
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

noncomputable def shifted_discriminant : Real :=
  9/4*log 2 + 1/2*log 3615 - log Real.pi

theorem shifted_discriminant_bounds :
    And (4.5112748377 <= shifted_discriminant) (shifted_discriminant <= 4.5112748378) := by
  have h1 := lower_correct (a := 669093120000000000000000000000000000000000000000000000000000000000000000000000000000000000) (b := 9740909103400243723735273786257172509709325999486951720356274542755870818396189281)
    (u := 180450993508176384) (by decide +kernel)
  have h2 := upper_correct (a := 669093120000000000000000000000000000000000000000000000000000000000000000000000000000000000) (b := 9740909103400243723611248679535973229007141632721470550286764591755646666300304656)
    (u := 180450993508376384) (by decide +kernel)
  let x : Real := 3.14159265358979323846
  let y : Real := 3.14159265358979323847
  have hx : 0 < x := by norm_num [x]
  have hy : 0 < y := by norm_num [y]
  have lx := Real.log_le_log hx Real.pi_gt_d20.le
  have ly := Real.log_le_log Real.pi_pos Real.pi_lt_d20.le
  have a : ((669093120000000000000000000000000000000000000000000000000000000000000000000000000000000000:Nat):Real)/((9740909103400243723735273786257172509709325999486951720356274542755870818396189281:Nat):Real) =
      (2^9*3615^2)/y^4 := by norm_num [y]
  have b : ((669093120000000000000000000000000000000000000000000000000000000000000000000000000000000000:Nat):Real)/((9740909103400243723611248679535973229007141632721470550286764591755646666300304656:Nat):Real) =
      (2^9*3615^2)/x^4 := by norm_num [x]
  rw [a, log_div (by norm_num) (by positivity), log_mul (by norm_num) (by norm_num),
    log_pow,log_pow,log_pow] at h1
  rw [b, log_div (by norm_num) (by positivity), log_mul (by norm_num) (by norm_num),
    log_pow,log_pow,log_pow] at h2
  change log x <= log Real.pi at lx
  change log Real.pi <= log y at ly
  norm_num [ticks,x,y] at h1 h2 lx ly
  unfold shifted_discriminant
  constructor <;> linarith only [h1,h2,lx,ly]

noncomputable def point_offset (B : Real) :=
  log 2 - shifted_discriminant + (B-2) + log (1+1/B) +
    (2+1/B) + 2/100000

noncomputable def edge_offset (B : Real) :=
  2*log 2 - 3/2*shifted_discriminant - 423/10000 +
    (B-2) + log B/2 + (2+2/B) - 19/100000

theorem contribution_at_signature (theta B E I : Real)
    (ht : 65535/131072 <= theta) (hu : theta <= 1/2)
    (hl : 19/2 <= B) (hh : B <= 15)
    (he : abs (E-(2+2/B)) <= 3/1000000)
    (hi : abs (I-(2*(log Real.pi+(B-2))+log B)) <= 1/1000000) :
    let v := 2+2/B
    let p := 1+2/v
    let ell := 9/4*log 2 + 1/2*log 3615
    And (log 2 - ell + (1-2*theta)*(log (1000*Real.pi)+1+1/4000) +
      theta*(2*(log Real.pi+(B-2)-log (p-1))+p*E) <= point_offset B)
      (edge_offset B <= 2*log 2-3/2*ell-423/10000+(1-theta)*log Real.pi+
        (1-2*theta)*(log (1000*Real.pi)+1)+theta*(I+2*E)) := by
  intro v p ell
  have hB : 0 < B := by linarith
  have hv : 0 < v := by unfold v; positivity
  have e : B-2+2 = B := by ring
  have h := milder_signature_cost theta (B-2) v p E I ht hu (by linarith)
    (by linarith) (by rw [e]) rfl he (by rwa [e])
  rw [e] at h
  have hz : log (p-1) = -log (1+1/B) := by
    rw [show p-1 = Inv.inv (1+1/B) by
      unfold p
      rw [add_sub_cancel_left, show 1+1/B = v/2 by unfold v; ring]
      simp]
    exact log_inv _
  have hp : p*v = v+2 := by unfold p; field_simp
  have hve : v = 2+2/B := rfl
  unfold point_offset edge_offset shifted_discriminant
  unfold ell
  have hvp : 2+1/B = p*v/2 := by rw [hp,hve]; ring
  constructor
  . rw [hvp, show log (1+1/B) = -log (p-1) by rw [hz, neg_neg]]
    linarith only [h.1]
  . linarith only [h.2,hve]

#print axioms shifted_discriminant_bounds
#print axioms contribution_at_signature

end OddLayers
