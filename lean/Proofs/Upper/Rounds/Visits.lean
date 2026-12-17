import Proofs.Upper.Rounds.Bounds

/-! At each root pay for one interrupted copy on restored sites,
irrespective of the number of repetitions made there. -/

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g b : List (Arc d)} {cs : List (List (Arc d))}


theorem Supply.zero (h : Supply G p C U cs) : Restores C cs.flatten := by
  have hs := h.1
  clear h
  induction cs with
  | nil => exact fun _ _ => effect_nil _
  | cons w cs ih =>
    rw [List.flatten_cons]
    exact (hs w List.mem_cons_self).1.append (ih fun _ hm => hs _ (List.mem_cons_of_mem _ hm))

theorem single_round (hl : G.length ≤ L) (hv : BoundUpdates G V)
    (hs : ∀ w ∈ cs, Restores C w ∧ ∃ q, SameComponent G p q ∧ Walk G q w q)
    (k : ℕ) :
    ∃ w, CopiesAt G p cs.flatten w k (connections L V cs.length) ∧
      Protected C (effort cs.flatten + connections L V cs.length) w := by
  induction cs with
  | nil =>
    refine ⟨[],⟨.nil _,[],Nat.zero_le _,?_⟩,protected_effort (Nat.zero_le _)⟩
    simp [copies]
  | cons b cs ih =>
    obtain ⟨hz,q,hq,hb⟩ := hs b List.mem_cons_self
    obtain ⟨u,hu,he⟩ := short_effort hq.1 hl hv
    obtain ⟨v,hv',hf⟩ := short_effort hq.2 hl hv
    obtain ⟨t,ht,hc⟩ := ih (fun _ hm => hs _ (List.mem_cons_of_mem _ hm))
    have ha : CopiesAt G p b (u ++ copies b k ++ v) k (2*(L*(1+V))) := by
      refine ⟨(hu.append (hb.copies k)).append hv',u ++ v,?_,?_⟩
      · rw [effort_append];omega
      · rw [List.append_assoc]
        exact List.perm_append_comm_assoc ..
    have hg : Protected C (effort b) (copies b k) :=
      (protected_effort le_rfl).repeat hz k
    have hp := ((protected_effort he).add hg).add (protected_effort hf)
    rw [List.flatten_cons,List.length_cons,
      show connections L V (cs.length+1) = 2*(L*(1+V))+connections L V cs.length by
        rw [connections,connections,Nat.succ_mul,Nat.add_comm]]
    exact ⟨_,ha.sequence ht,(hp.add hc).mono (by rw [effort_append];omega)⟩

structure Schedule (G : List (Arc d)) (p : ℕ) (C U : Finset (Fin d))
    (g w : List (Arc d)) (k A X : ℕ) : Prop where
  copies : CopiesAt G p g w k A
  small : Protected C (effort g+A) w
  large : Protected U (X+A) w

namespace Schedule

theorem empty (G : List (Arc d)) (p : ℕ) (C U : Finset (Fin d)) (g : List (Arc d)) (A X : ℕ) :
    Schedule G p C U g [] 0 A X :=
  ⟨.nil ..,protected_effort (Nat.zero_le _),protected_effort (Nat.zero_le _)⟩

theorem mono (h : Schedule G p C U g w k A X) (ha : A ≤ B) (hx : X ≤ Y) :
    Schedule G p C U g w k B Y :=
  ⟨h.copies.mono ha,h.small.mono (by omega),h.large.mono (by omega)⟩

theorem append (h : Schedule G p C U cs.flatten u k A X)
    (e : Schedule G p C U cs.flatten v n B Y) (hs : Supply G p C U cs) (hy : Y ≤ X+k) :
    Schedule G p C U cs.flatten (u ++ v) (k+n) (A+B) X := by
  refine ⟨h.copies.append e.copies,h.small.bind e.small (by omega) ?_,
    h.large.bind e.large (by omega) ?_⟩
  · intro i hi
    have := h.copies.reset (hs.zero i hi)
    omega
  · intro i hi
    have := h.copies.gain (hs.2 i hi)
    omega

end Schedule
end VASS.Ordinary.Travel
