import Statements.EvenSpecification
import Proofs.Upper.EvenMachine.Theorem

/-! Increase the coefficient once, independently of the dimension,
to cover both encodings of size and both costs. -/

namespace VASS.Ordinary.EvenMachine

theorem cutoff_coeff {k a b : ℕ} (h : a ≤ b) (s : ℕ) :
    cutoff k a s ≤ cutoff k b s := by
  apply F_mono
  exact (iterate_nat_mono (F_mono 2) a (Nat.add_le_add_left h s)).trans
    (iterate_nat_le (le_F 2) h _)

theorem uniform_bounds : UniformBounds := by
  obtain ⟨a,ha⟩ := even_bound
  obtain ⟨q,b,M,hM,_⟩ := uniform_tape
  refine ⟨q,max a (b+4),M,fun d A hd he => ?_⟩
  have hsize : (pack A).length ≤ 3*A.size+3 := by
    have := (size_bounds A).2
    omega
  have ht : cutoff (d/2) b (pack A).length ≤ cutoff (d/2) (max a (b+4)) A.size :=
    (F_mono _ (elementary_pad hsize b)).trans (cutoff_coeff (le_max_right _ _) _)
  obtain ⟨v,hv,hr⟩ := hM d A hd he
  refine ⟨⟨?_,Short.reachable⟩,v,hv.later ht,hr⟩
  intro h
  obtain ⟨w,hw,hl⟩ := ha d A ⟨hd,he⟩ h
  exact ⟨w,hw,hl.trans (cutoff_coeff (le_max_left _ _) _)⟩

end VASS.Ordinary.EvenMachine
