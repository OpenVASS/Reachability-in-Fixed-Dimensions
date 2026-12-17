import Proofs.Upper.Normals.Integral

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g : Price d} {x y : Stock d}

variable {M N E B Q : ℕ} {S : Set (Price d)} {a b : Price d}

def eliminate (f a b : Price d) : Price d := fun i =>
  charge f a * b i - charge f b * a i

theorem eliminate_bound (hf : PriceBound f N) (ha : PriceBound a M) (hb : PriceBound b M) :
    PriceBound (eliminate f a b) (generatorSize d M N) := by
  intro i
  unfold eliminate generatorSize
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul (charge_bound hf ha) (hb i))
    (Nat.mul_le_mul (charge_bound hf hb) (ha i))

def cancel (f : Price d) (x y : Stock d) := evaluate f x • y - evaluate f y • x

theorem eliminate_lift (f a b : Price d) :
    liftRow (eliminate f a b) = cancel f (liftRow a) (liftRow b) := by
  rw [cancel,evaluate_lift,evaluate_lift]
  funext i;simp [eliminate,liftRow]

theorem cancel_span (f a : Price d) (hx : x ∈ Submodule.span ℝ (liftRow '' S)) :
    cancel f (liftRow a) x ∈ Submodule.span ℝ (liftRow '' (eliminate f a '' S)) := by
  induction hx using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨u,hu,rfl⟩ := hb
    rw [← eliminate_lift]
    exact Submodule.subset_span ⟨_,⟨u,hu,rfl⟩,rfl⟩
  | zero =>
    rw [cancel,evaluate_zero,smul_zero,zero_smul,sub_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have he : cancel f (liftRow a) (x+y) = cancel f (liftRow a) x + cancel f (liftRow a) y := by
      unfold cancel;rw [evaluate_add,smul_add,add_smul];abel
    rw [he];exact Submodule.add_mem _ hx hy
  | smul t x _ hx =>
    have he : cancel f (liftRow a) (t • x) = t • cancel f (liftRow a) x := by
      unfold cancel;rw [Visits.eval_scale,smul_sub,smul_comm _ t,mul_smul]
    rw [he];exact Submodule.smul_mem _ _ hx

theorem wall_generators : WallGenerators := by
  intro d H f M N hs hf hn
  obtain ⟨S,hS,he⟩ := hs
  obtain ⟨a,ha,hne⟩ := active_generator he hf
  have hem (b) (hb : b ∈ S) : liftRow b ∈ H := by
    rw [← he];exact Submodule.subset_span ⟨_,hb,rfl⟩
  refine ⟨eliminate f a '' S,?_,le_antisymm ?_ ?_⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact eliminate_bound hn (hS _ ha) (hS _ hb)
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨b,hb,rfl⟩,rfl⟩
    rw [eliminate_lift]
    exact scaled_diff _ _ _ (hem _ ha) (hem _ hb)
  · intro v hv
    obtain ⟨hm,h₀⟩ := mem_wall.mp hv
    rw [← he] at hm
    have ht := cancel_span f a hm
    rw [cancel,h₀,zero_smul,sub_zero] at ht
    have ht' := Submodule.smul_mem _ (evaluate f (liftRow a))⁻¹ ht
    rwa [inv_smul_smul₀ hne] at ht'

end VASS.Linear.Grouping
