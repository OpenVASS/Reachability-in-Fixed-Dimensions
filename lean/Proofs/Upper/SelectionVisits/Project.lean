import Statements.SelectionVisits
import Proofs.Upper.SelectionScan.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ} {P : Portion d} {ps : List (Portion d)}

theorem rankOn_silent (H : Space d) (hs : F ⊆ W) :
    rankOn (silentSpace H F) W + rankOn H F = rankOn H W := by
  have he : silentSpace (silentSpace H F) W = silentSpace H W := by
    ext z
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun i hi => h.2 i (hs hi)⟩,h.2⟩⟩
  have h := rank_sum (silentSpace H F) W
  rw [he] at h
  have := rank_sum H F
  have := rank_sum H W
  omega

theorem storage_rank : StorageRank := by
  intro d G K f H W F hg hs he hq
  have hle : cycleSpace K ≤ silentSpace H F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,⟨⟨p,hp⟩,_⟩,rfl⟩
    have hc := closed_space (hp.map f _ he (fun _ => rfl) (fun _ => rfl))
    rw [effect_relabel] at hc
    exact ⟨hg hc,fun i hi => by simp [liftRow,hq p w hp i hi]⟩
  exact (Nat.add_le_add_right (rankOn_le hle W) _).trans_eq (rankOn_silent H hs)

theorem below_project (h : Travel.Below W α w B) (f : ℕ → ℕ) :
    Travel.Below W α (w.map (Travel.relabel f)) B := by
  intro a b he
  obtain ⟨u,v,hv,rfl,rfl⟩ := List.map_eq_append_iff.mp he
  rw [effect_relabel]
  exact h u v hv

def Portion.down (f : ℕ → ℕ) (P : Portion d) : Portion d :=
  ⟨f P.start,f P.finish,P.old,P.word.map (Travel.relabel f),P.guard,P.keep,P.pump.map (Travel.relabel f)⟩

theorem Portion.Valid.project (h : P.Valid K B) (he : ∀ a ∈ K, Travel.relabel f a ∈ G) :
    (P.down f).Valid G B := by
  refine ⟨h.walk.map f _ he (fun _ => rfl) (fun _ => rfl),relabel_legal.mpr h.legal,
    below_project h.bound f,h.subset,?_,h.loop.map f _ he (fun _ => rfl) (fun _ => rfl),
    relabel_legal.mpr ?_,?_,?_⟩
  · obtain ⟨u,hu⟩ := h.suffix
    exact ⟨u.map (Travel.relabel f),by simp [down,hu]⟩
  · simpa only [exit,down,effect_relabel] using h.safe
  · simpa only [Restores,down,effect_relabel] using h.flat
  · simpa only [down,effect_relabel] using h.gain

theorem Portions.project (h : Portions K B p q α w W F ps) (he : ∀ a ∈ K, Travel.relabel f a ∈ G) :
    Portions G B (f p) (f q) α (w.map (Travel.relabel f)) W F (ps.map (Portion.down f)) := by
  induction h with
  | nil => exact .nil ..
  | cons hp _ ih =>
    rw [List.map_append,List.map_cons]
    refine .cons (hp.project he) ?_
    simpa only [Portion.exit,Portion.down,effect_relabel] using ih

theorem WithinCuts.project (h : WithinCuts K W p q α w B) (he : ∀ a ∈ K, Travel.relabel f a ∈ G) :
    WithinCuts G W (f p) (f q) α (w.map (Travel.relabel f)) B := by
  obtain ⟨D,ps,hp,hc,hd,hb⟩ := h
  exact ⟨D,_,hp.project he,by simpa only [List.length_map] using hc,hd,below_project hb f⟩

end VASS.Ordinary.Raw.Terminal
