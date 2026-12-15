import LogLaws
import WindowLemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-! Explicit multiplicities for the archimedean and five finite
blocks. The fifth slot is empty for the degree-three extension.
The two entries at this slot encode the sole mixed low endpoint. -/

namespace OddLayers
open Real
set_option autoImplicit false
set_option maxHeartbeats 1700000

structure block_counts (D theta r29 : Real) where
  m : Fin 6 -> Nat
  mc : (m 0 : Real) = theta*D
  m16 : (m 1 : Real) = D/32
  m9 : (m 2 : Real) = D/4
  m25 : (m 3 : Real) = D/4
  m29 : (m 4 : Real) = r29*D
  m41 : (m 5 : Real) = D/8

noncomputable def share29 : Fin 6 -> Real := ![1,1,1,1,81/500,1]

theorem admissible_share29 (i : Fin 6) : And (0 <= share29 i) (share29 i <= 1) := by
  have h : Or (i = 0) (Or (i = 1) (Or (i = 2) (Or (i = 3) (Or (i = 4) (i = 5))))) := by
    have t : forall j : Fin 6, Or (j = 0) (Or (j = 1) (Or (j = 2)
        (Or (j = 3) (Or (j = 4) (j = 5))))) := by decide
    exact t i
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [share29]

noncomputable def make_metric (D base : Real) (u v : Fin 6 -> Real)
    (alt : Real) : phase_metric (Fin 6) :=
  phase_metric.mk (D*base) u ![u 0,u 1,u 2,u 3,alt,u 5] v

noncomputable def weighted_low (theta r29 base : Real) (u : Fin 6 -> Real) (alt : Real) :=
  base + theta*u 0 + u 1/32 + u 2/4 + u 3/4 +
    r29*(81/500*u 4 + 419/500*alt) + u 5/8

noncomputable def weighted_high (theta r29 base : Real) (v : Fin 6 -> Real) :=
  base + theta*v 0 + v 1/32 + v 2/4 + v 3/4 + r29*v 4 + v 5/8

theorem scale_block_metric {D theta r29 : Real} (C : block_counts D theta r29)
    (base : Real) (u v : Fin 6 -> Real) (alt : Real) :
    And ((make_metric D base u v alt).low C.m share29 = D*weighted_low theta r29 base u alt)
      ((make_metric D base u v alt).high C.m = D*weighted_high theta r29 base v) := by
  constructor
  . simp [make_metric,phase_metric.low,low_cost,share29,Fin.sum_univ_succ,
      C.mc,C.m16,C.m9,C.m25,C.m29,C.m41,weighted_low]
    ring
  . simp [make_metric,phase_metric.high,high_cost,Fin.sum_univ_succ,
      C.mc,C.m16,C.m9,C.m25,C.m29,C.m41,weighted_high]
    ring

structure complex_profile (B : Real) where
  energy : Real
  logI : Real
  lower : 19/2 <= B
  upper : B <= 15
  he : abs (energy-(2+2/B)) <= 3/1000000
  hi : abs (logI-(2*(log Real.pi+(B-2))+log B)) <= 1/1000000

noncomputable def real_point_base (theta : Real) :=
    log 2 - (9/4*log 2 + 1/2*log 3615) +
      (1-2*theta)*(log (1000*Real.pi)+1+1/4000)

noncomputable def real_edge_base (theta : Real) :=
    2*log 2-3/2*(9/4*log 2 + 1/2*log 3615)-423/10000+
      (1-theta)*log Real.pi + (1-2*theta)*(log (1000*Real.pi)+1)

noncomputable def complex_profile.X {B : Real} (q : complex_profile B) :=
  let p := 1+2/(2+2/B)
  2*(log Real.pi+(B-2)-log (p-1)) + p*q.energy

noncomputable def complex_profile.Z {B : Real} (q : complex_profile B) :=
  q.logI+2*q.energy

theorem complex_profile.bounds {B : Real} (q : complex_profile B)
    {theta : Real} (hl : 65535/131072 <= theta) (hh : theta <= 1/2) :
    And (real_point_base theta + theta*q.X <= point_offset B)
      (edge_offset B <= real_edge_base theta + theta*q.Z) :=
  contribution_at_signature theta B q.energy q.logI hl hh q.lower q.upper q.he q.hi

#print axioms scale_block_metric
#print axioms complex_profile.bounds

end OddLayers
