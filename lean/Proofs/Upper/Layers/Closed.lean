import Proofs.Upper.Layers.Order

namespace VASS.Ordinary.Travel.Layer

variable {d p q r k m n L V l z : ℕ} {G w u v : List (Arc d)}
    {a : Arc d} {c : ℕ → Check d} {x : Row d} {j : Check d}


theorem equal_stage (ha : a ∈ graph G m c) (he : stage a.src = stage a.dst) :
    ∃ k ≤ m, ∃ b ∈ G, copy k b = a := by
  rcases mem.mp ha with hg|⟨k,_,rfl|rfl⟩
  · exact hg
  · simp only [debit,stage_port,stage_middle] at he;omega
  · simp only [refund,stage_port,stage_middle] at he;omega

theorem project (h : Walk (graph G m c) p w q) (hs : stage p = stage q) :
    Walk G (original p) (w.map (relabel original)) (original q) := by
  induction h with
  | nil => exact .nil _
  | @cons a w q ha hw ih =>
    have he := le_antisymm (order ha) ((ordered hw).trans hs.ge)
    obtain ⟨k,_,b,hb,rfl⟩ := equal_stage ha he
    have ht := ih (he.symm.trans hs)
    simp only [copy,relabel,original_port,List.map_cons] at ht ⊢
    exact Walk.cons hb ht

theorem changes_relabel (f : ℕ → ℕ) (w : List (Arc d)) :
    changes (w.map (relabel f)) = changes w := by
  unfold changes
  rw [List.map_map];rfl

theorem embed (hk : k ≤ m) (h : Walk G p w q) :
    Walk (graph G m c) (port k p) (w.map (copy k)) (port k q) :=
  h.map _ _ (fun a ha => mem.mpr (.inl ⟨k,hk,a,ha,rfl⟩)) (fun _ => rfl) (fun _ => rfl)

theorem vacant (h : Walk (graph G m c) p w p) (he : ¬∃ k ≤ m, stage p = 2*k) :
    w = [] := by
  cases h with
  | nil => rfl
  | cons ha hw =>
    obtain ⟨k,hk,b,_,rfl⟩ := equal_stage ha (le_antisymm (order ha) (ordered hw))
    exact (he ⟨k,hk,stage_port ..⟩).elim

theorem same_original (h : SameComponent (graph G m c) p q) :
    SameComponent G (original p) (original q) := by
  have he := same h
  obtain ⟨⟨_,hu⟩,⟨_,hv⟩⟩ := h
  exact ⟨⟨_,project hu he⟩,⟨_,project hv he.symm⟩⟩

theorem native (h : Native G l z) : Native (graph G m c) l z := by
  intro p
  by_cases ht : ∃ k ≤ m, stage p = 2*k
  · obtain ⟨k,hk,he⟩ := ht
    obtain ⟨H,F,hl,hv,hf⟩ := h (original p)
    refine ⟨H,F,hl,hv,?_⟩
    intro q hq
    obtain ⟨r,x,y,hm⟩ := hf _ (same_original hq)
    refine ⟨r,x,y,?_,?_⟩
    · intro w hw
      obtain ⟨u,hu,hi,hh⟩ := hm.project _ (project hw rfl)
      exact ⟨u,hu,hi,hh.trans (changes_relabel ..)⟩
    · intro v hv hi
      obtain ⟨w,hw,hc⟩ := hm.lift _ hv hi
      have hh := embed (c := c) hk hw
      rw [rebuild ((same hq).symm.trans he)] at hh
      exact ⟨_,hh,(changes_relabel ..).trans hc⟩
  · refine ⟨[],∅,Nat.zero_le _,by simp [BoundUpdates],?_⟩
    intro q hq
    refine ⟨q,0,0,?_,?_⟩
    · intro w hw
      have he := vacant hw (fun ⟨k,hk,he⟩ => ht ⟨k,hk,(same hq).trans he⟩)
      subst w
      exact ⟨[],.nil _,by simp [Inside,Restores],rfl⟩
    · exact fun _ hv _ => ⟨_,hv.mono (List.nil_subset _),rfl⟩

theorem generated (hg : Generated (graph G m c) x) : Generated G x := by
  induction hg with
  | zero => exact .zero
  | cycle hw =>
    have ht := Generated.cycle (project hw rfl)
    rw [effect_relabel] at ht
    exact ht
  | add _ _ ih ig => exact .add ih ig
  | scale k _ ih => exact .scale k ih

theorem checks : Checks := by
  intro d G m L V l z c hl hv hn hc
  exact ⟨length hl,updates hv hc,native hn,forced G m c,fun _ => generated⟩

end VASS.Ordinary.Travel.Layer
