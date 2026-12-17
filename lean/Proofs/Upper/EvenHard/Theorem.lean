import Proofs.Upper.EvenHard.Graph
import Proofs.Upper.EvenHard.Magnitude
import Proofs.Upper.EvenMachine.Encoding
import Proofs.Upper.Embedding

/-! A predecessor-time reduction to the exact binary language
used by the upper bound. The constructed instances have zero
endpoint vectors and only signed coordinate unit updates. -/

namespace VASS.Ordinary.EvenMachine

open Numerical

theorem pack_reduction {d k : ℕ} (hk : 3 ≤ k) (i : Fin d)
    {p : Word → Program (Fin d)} (hp : Printable (inputs k) p) :
    ReductionTime k (fun w => pack (ordinaryInstance ((p w).graph i))) := by
  have h := written_instance (k := k) (fun hn => written_magnitude hn) (hp.edges i)
  exact numerical_reduction hk (h.encode.subst (u := id) (input_ok k))

theorem binary_hard_all (d : ℕ) (hd : 6 ≤ d) :
    ManyOneHard (d/2) (language d) := by
  have hk : 3 ≤ d/2 := by omega
  intro L hL
  obtain ⟨i,p,hp,he⟩ := lower_bound d hd L (hL.inClass hk)
  refine ⟨_,pack_reduction hk i hp,fun w => ?_⟩
  exact (he w).trans ((ordinary_iff _).trans (language_pack _).symm)

theorem binary_hard (d : ℕ) (hd : 6 ≤ d) (_he : d % 2 = 0) :
    ManyOneHard (d/2) (language d) :=
  binary_hard_all d hd

end VASS.Ordinary.EvenMachine
