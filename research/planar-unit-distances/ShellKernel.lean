import ShellSum

/-! Row contraction of the full displacement kernel on the grid.
The two axial sums include the diagonal as prescribed by shellD. -/
namespace OddLayers
namespace Shell
open Real UnitDistance.Local
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem grid_cast_overlap {g : Grid} (hq : 2 <= g.q) (i j : Nat) :
    (g.overlap i j : Real) =
      ((g.k:Real)+1)*shellMass g.q i*shellMass g.q j*g.edgeWeight (i,j) +
        (Finset.range g.n).sum (fun r =>
          shellMass g.q j*shellD g.q i r*g.edgeWeight (r,j) +
          shellMass g.q i*shellD g.q j r*g.edgeWeight (i,r)) := by
  dsimp only [Grid.overlap]
  rw [grid_sum_range]
  simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_one,grid_cast_shell_size hq,
    grid_cast_shell_factor hq,Grid.edgeWeight]

theorem grid_kernel_row {g : Grid} (hq : 2 <= g.q) {x : Prod Nat Nat}
    (hx : Membership.mem g.indexSet x) :
    g.indexSet.sum (fun y => shellKernel g.q g.k x.1 x.2 y.1 y.2 * g.edgeWeight y) =
      (g.overlap x.1 x.2 : Real) := by
  have hi := Finset.mem_product.mp hx
  have hu : Membership.mem (Finset.range g.n) x.1 := hi.1
  have hv : Membership.mem (Finset.range g.n) x.2 := hi.2
  rw [grid_cast_overlap hq,Grid.indexSet]
  erw [Finset.sum_product]
  simp only [shellKernel,add_mul,Finset.sum_add_distrib,mul_ite,ite_mul,mul_zero,zero_mul,mul_one]
  have hh (r : Nat) :
      (Finset.range g.n).sum (fun t => if And (x.1=r) (x.2=t) then
        ((g.k:Real)+1)*shellMass g.q x.1*shellMass g.q x.2*g.edgeWeight (r,t) else 0) =
      if x.1=r then ((g.k:Real)+1)*shellMass g.q x.1*shellMass g.q x.2*
        g.edgeWeight (r,x.2) else 0 := by
    by_cases h : x.1 = r
    . simp [h,hv]
    . simp [h]
  simp only [add_mul,one_mul] at hh
  simp only [one_mul,hh]
  simp [Finset.sum_ite_irrel,hu,hv,add_assoc]

theorem grid_shell_contraction {g : Grid} (hq : 2 <= g.q) (f : Prod Nat Nat -> Real) :
    g.indexSet.sum (fun x => g.indexSet.sum (fun y =>
      (g.edgeWeight x * f x) * shellKernel g.q g.k x.1 x.2 y.1 y.2 * g.edgeWeight y)) =
    g.indexSet.sum (fun x => g.pointMass x * f x) := by
  apply Finset.sum_congr rfl
  intro x hx
  simp only [mul_assoc,<- Finset.mul_sum]
  rw [grid_kernel_row hq hx]
  simp only [Grid.pointMass,Grid.atIndex,Nat.cast_mul,Grid.edgeWeight]
  ring

theorem grid_kernel_mass {g : Grid} (hq : 2 <= g.q) :
    g.indexSet.sum (fun x => g.indexSet.sum (fun y =>
      g.edgeWeight x * shellKernel g.q g.k x.1 x.2 y.1 y.2 * g.edgeWeight y)) =
    (total g.marks:Real) := by
  rw [grid_cast_total]
  simpa only [mul_one] using grid_shell_contraction hq (fun _ => 1)

#print axioms grid_kernel_row
#print axioms grid_shell_contraction
#print axioms grid_kernel_mass
end Shell
end OddLayers
