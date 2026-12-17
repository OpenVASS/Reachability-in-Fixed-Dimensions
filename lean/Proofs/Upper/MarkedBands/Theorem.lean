import Proofs.Upper.MarkedBands.Levels
import Proofs.Upper.MarkedBands.Letters

/-! The starts of the supply, payment and last groups carry the same mark. The last group repeats every required high reading. -/

namespace VASS.Linear.Greedy.Marks

variable {d k : ℕ} {X A I : Type} {mark : X → Finset A} {a : A}
    {f : X → I} {r : X → Fin d → ℝ} {s : ℕ → ℝ}
    {w u v t : List X} {x : X} {gs hs : List (List X)}
    {S : Finset (Fin d)} {B : Finset (Profile d I)}

theorem marked_bands : MarkedBands := by
  intro d X A I mark a f r s S k gs hs B hm hd hmark hu hb
  have h₂ : Blocks (profile f r s) B ((k+1)+2) hs := hb
  obtain ⟨ds,bs,rfl,hds,hbs⟩ := h₂.divide
  obtain ⟨es,vs,rfl,hes,hvs⟩ := Blocks.divide (a:=1) (b:=1) hbs
  obtain ⟨h,J,hJ⟩ := find_band hm hd hu hvs.full
  have hd' : Marked mark a ds :=
    fun _ hx => hmark _ (List.mem_append_right _ (List.mem_append_left _ hx))
  have he' : Marked mark a es :=
    fun _ hx => hmark _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ hx)))
  have hv' : Marked mark a vs :=
    fun _ hx => hmark _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ hx)))
  refine ⟨ds.flatten,es.flatten,vs.flatten,letters B,h,J,by simp,?_,
    begins_block hd' hds,begins_block he' hes,begins_block hv' hvs,
    uses_letters hu,complete_letters hds,full_letters hes.full,full_letters hvs.full,hJ⟩
  apply begins_group hmark
  cases hvs
  simp

end VASS.Linear.Greedy.Marks
