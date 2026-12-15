import CatalogTransfer
import CostsA
import CostsB
import CostsC
import CostsD

/-! The two concrete pairs of endpoint profiles, using all 19 shell
bounds. The second allocation uses no primes over 29. -/

namespace OddLayers
open Shell
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

noncomputable def dyadic_cost_band
    (a : complex_profile (50000/5145)) (b : complex_profile (50000/3400)) :
    cost_band (1/4) 17.67905 30.395 := by
  refine cost_band.mk
    (cost_row.mk ![a.X, gridAQ16K6.X, gridAQ9K7.X, gridAQ25K5.X, gridAQ707281K0.X, gridAQ2825761K0.X]
      ![b.X, gridBQ16K9.X, gridBQ9K12.X, gridBQ25K8.X, gridBQ707281K1.X, gridBQ2825761K1.X] gridAQ707281K1.X)
    (cost_row.mk ![a.Z, gridAQ16K6.Z, gridAQ9K7.Z, gridAQ25K5.Z, gridAQ707281K0.Z, gridAQ2825761K0.Z]
      ![b.Z, gridBQ16K9.Z, gridBQ9K12.Z, gridBQ25K8.Z, gridBQ707281K1.Z, gridBQ2825761K1.Z] gridAQ707281K1.Z)
    (cost_row.mk ![0, gridAQ16K6.H, gridAQ9K7.H, gridAQ25K5.H, gridAQ707281K0.H, gridAQ2825761K0.H]
      ![0, gridBQ16K9.H, gridBQ9K12.H, gridBQ25K8.H, gridBQ707281K1.H, gridBQ2825761K1.H] gridAQ707281K1.H) ?_
  intro theta hl hu
  have ha := a.bounds hl hu
  have hb := b.bounds hl hu
  have h1 := phase_A_bounds
  have h2 := phase_B_bounds
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  all_goals simp [cost_row.lower, cost_row.upper, weighted_low, weighted_high]
  . linarith only [ha.1,h1.1]
  . linarith only [hb.1,h2.1]
  . linarith only [ha.2,h1.2.1]
  . linarith only [hb.2,h2.2.1]
  . linarith only [h1.2.2]
  . linarith only [h2.2.2]

#print axioms dyadic_cost_band

noncomputable def cubic_cost_band
    (a : complex_profile (50000/4500)) (b : complex_profile (50000/3790)) :
    cost_band (0) 19.974 23.6192 := by
  refine cost_band.mk
    (cost_row.mk ![a.X, gridCQ16K7.X, gridCQ9K9.X, gridCQ25K6.X, 0, gridCQ2825761K1.X]
      ![b.X, gridDQ16K8.X, gridDQ9K10.X, gridDQ25K7.X, 0, gridDQ2825761K1.X] 0)
    (cost_row.mk ![a.Z, gridCQ16K7.Z, gridCQ9K9.Z, gridCQ25K6.Z, 0, gridCQ2825761K1.Z]
      ![b.Z, gridDQ16K8.Z, gridDQ9K10.Z, gridDQ25K7.Z, 0, gridDQ2825761K1.Z] 0)
    (cost_row.mk ![0, gridCQ16K7.H, gridCQ9K9.H, gridCQ25K6.H, 0, gridCQ2825761K1.H]
      ![0, gridDQ16K8.H, gridDQ9K10.H, gridDQ25K7.H, 0, gridDQ2825761K1.H] 0) ?_
  intro theta hl hu
  have ha := a.bounds hl hu
  have hb := b.bounds hl hu
  have h1 := phase_C_bounds
  have h2 := phase_D_bounds
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  all_goals simp [cost_row.lower, cost_row.upper, weighted_low, weighted_high]
  . linarith only [ha.1,h1.1]
  . linarith only [hb.1,h2.1]
  . linarith only [ha.2,h1.2.1]
  . linarith only [hb.2,h2.2.1]
  . linarith only [h1.2.2]
  . linarith only [h2.2.2]

#print axioms cubic_cost_band

end OddLayers
