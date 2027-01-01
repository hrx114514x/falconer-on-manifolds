import Falconer.RenBranchLocalProfileHelpers
import Falconer.RenGraphNiceTransfers

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

/-- Actual local uniform point descendants satisfy their prescribed
superlinear branching slope at every real physical ball/cube radius.
All discrete mesh losses are paid explicitly: 4^d for actual
coarse cube intersections, 2^T for the fixed block rounding, and
one bit per branching bin. -/
theorem renBranchDescendants_point_profile
    (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T m a b : ℕ) (hab : a≤b) (hbm : b ≤ m)
    (br : ℕ→ℕ)
    (hbr : ∀ n < m, ∀ q∈G.image (renBranchAddr T (n+1)),
      2^(br n)≤(renBranchDescendants G T n (n+1) q).card ∧
      (renBranchDescendants G T n (n+1) q).card≤2^(br n+1))
    (q : Fin d→ℤ) (hq : q∈G.image (renBranchAddr T b))
    (s E : ℝ) (hs : 0≤s) (hE : 0≤E)
    (hprefix : ∀ c, a ≤ c → c≤b →
      s*((T*(b-c):ℕ):ℝ)-E≤(∑ j∈Finset.range (b-c),br (c+j):ℕ))
    (o : Fin d→ℝ) :
    renGraphPointProfile basis (renDepthRadius (T*(b-a))) o
      (renBranchDescendants G T a b q) ((4:ℝ)^d*(2:ℝ)^(b-a)*(2:ℝ)^(E+s*T)) s := by
  let P := renBranchDescendants G T a b q
  let N := T*(b-a)
  let δ := renDepthRadius N
  intro c₀ r hr hr1
  obtain ⟨c,hac,hcb,hR,hRround⟩ := renBranch_radius_round T a b hab r hr hr1
  let n := T*(b-c)
  let Δ := renDepthRadius n
  have hΔpos : 0<Δ := renDepthRadius_pos n
  have hn : n≤N := Nat.mul_le_mul_left T (by omega)
  let A := ∑ j∈Finset.range (c-a),br (a+j)
  let B := ∑ j∈Finset.range (b-c),br (c+j)
  have hAB : A+B=∑ j∈Finset.range (b-a),br (a+j) := renBranch_sum_split br a c b hac hcb
  have hTotal : 2^(A+B)≤P.card := by
    rw [hAB]
    have hh := renBranchDescendants_bounds G T m br hbr a (b-a) (by omega)
    have h : a+(b-a)=b := by omega
    rw [h] at hh
    exact (hh q hq).1
  let M := 2^(A+(c-a))
  let π := RenGraphNetTube.coarsePoint o δ Δ
  have hπ : π=renBranchAddr T (c-a) := by
    funext p
    rw [show π p=renBranchAddr 1 (N-n) p from renBranch_coarsePoint_eq hn o p]
    have he : N-n=T*(c-a) := by
      unfold N n
      rw [←Nat.mul_sub]
      congr 1
      omega
    rw [he]
    ext i
    simp [renBranchAddr]
  have hF : ∀ z∈P.image π,(P.filter fun p=>π p=z).card≤M := by
    intro z hz
    rw [hπ] at hz ⊢
    rw [renBranchDescendants_fibre G T a c b hac hcb q z hz]
    have hZ : z∈G.image (renBranchAddr T c) := by
      rw [renBranchDescendants_image G T a c b hac hcb q] at hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1
    have hh := renBranchDescendants_bounds G T m br hbr a (c-a) (by omega)
    have h : a+(c-a)=c := by omega
    rw [h] at hh
    exact (hh z hZ).2
  have hCount := renBranch_cube_from_coarse_fibres basis o N n hn P c₀ r
    ((renDepthRadius_pos N).le.trans hr) hR M hF
  have hCount' : (renGraphPointCubeCount basis o δ P c₀ r:ℝ)≤(4:ℝ)^d*M := by exact_mod_cast hCount
  have hP : (2:ℝ)^(A+B:ℕ)≤P.card := by exact_mod_cast hTotal
  have hExp : ((A+(c-a):ℕ):ℝ)≤((b-a:ℕ):ℝ)+E-(n:ℝ)*s+((A+B:ℕ):ℝ) := by
    have hh := hprefix c hac hcb
    change s*(n:ℝ)-E≤(B:ℝ) at hh
    have hlen : ((c-a:ℕ):ℝ)≤((b-a:ℕ):ℝ) := by exact_mod_cast (show c-a≤b-a by omega)
    push_cast
    linarith only [hh,hlen]
  have hM : (M:ℝ)≤(2:ℝ)^(b-a)*(2:ℝ)^E*Δ^s*P.card := by
    calc
      _ = (2:ℝ)^((A+(c-a):ℕ):ℝ) := by rw [Real.rpow_natCast]; unfold M; norm_cast
      _ ≤ (2:ℝ)^(((b-a:ℕ):ℝ)+E-(n:ℝ)*s+((A+B:ℕ):ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
      _ = (2:ℝ)^(b-a)*(2:ℝ)^E*Δ^s*(2:ℝ)^(A+B:ℕ) := by
        rw [show ((b-a:ℕ):ℝ)+E-(n:ℝ)*s+((A+B:ℕ):ℝ)=
          (((b-a:ℕ):ℝ)+E+(-(n:ℝ)*s))+((A+B:ℕ):ℝ) by ring,
          Real.rpow_add (by norm_num : 0<(2:ℝ)),Real.rpow_add (by norm_num : 0<(2:ℝ)),
          Real.rpow_add (by norm_num : 0<(2:ℝ)),Real.rpow_natCast,Real.rpow_natCast,
          ←renBranch_depth_rpow n s]
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)
  have hRpow : Δ^s≤(2:ℝ)^(s*T)*r^s := by
    calc
      _ ≤ ((2:ℝ)^T*r)^s := Real.rpow_le_rpow (renDepthRadius_pos n).le hRround hs
      _ = _ := by
        rw [Real.mul_rpow (by positivity) ((renDepthRadius_pos N).le.trans hr),
          ←Real.rpow_natCast (2:ℝ) T,←Real.rpow_mul (by norm_num : 0≤(2:ℝ)),mul_comm (T:ℝ) s]
  calc
    _ ≤ (4:ℝ)^d*M := hCount'
    _ ≤ (4:ℝ)^d*((2:ℝ)^(b-a)*(2:ℝ)^E*Δ^s*P.card) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ ≤ (4:ℝ)^d*((2:ℝ)^(b-a)*(2:ℝ)^E*((2:ℝ)^(s*T)*r^s)*P.card) := by gcongr
    _ = _ := by rw [Real.rpow_add (by norm_num : 0<(2:ℝ))]; ring

end
end Falconer
