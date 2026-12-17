import Proofs.Upper.ScanForm.Init
import Proofs.Upper.ScanForm.Extract
import Proofs.Upper.ScanForm.Coefficients

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

noncomputable section
open scoped Classical

variable {d K C P R W S Q T D H p q : ℕ} {G : List (Arc d)}
  {J U : Finset (Fin d)} {V : Submodule ℝ (Stock d)}

open Scan in
theorem scan_form : ScanForm := by
  intro d G J U V K W C S Q T D p q b s hv hd hw hc hs hh h
  have hsize := cube (C := C) h hd hs
  refine ⟨(form C J s).data (J \ U),rfl,span h,init h hw hv,old_nn h,old_eq s,
    ?_,hsize.1,hsize.2,add_size h hw hc,fits h hc _,?_⟩
  · intro a E ha j
    rw [sheet_eval]
    exact old_tests ha j
  · intro X _ f e x a z hf he hx hb hz
    have hr (t : (form C J s).U) :
        1 ≤ (form C J s).valI t (fun i => a i) (f ∘ e) := by
      rw [← sheet_read (J \ U)]
      exact hz.strict t
    obtain ⟨t,ht,hℓ,ho,_,hm⟩ := extract h hf hx e he hr
    refine ⟨t,⟨hℓ.le.trans (hs.trans hh),U,a,ht,hb,fun i => ?_⟩,ho⟩
    rw [← hm]
    exact hz.final i

end
end VASS.Ordinary.Raw.Terminal
