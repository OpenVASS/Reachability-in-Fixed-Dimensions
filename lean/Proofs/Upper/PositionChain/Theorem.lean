import Proofs.Upper.PositionChain.Cover

/-! The stock difference at a boundary equals the cumulative erased
update. This invariant is needed only on each return's own guards. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Shorten
open scoped Classical

variable {d k h t b p q r L M R B H m n : ℕ} {S T : Finset (Fin d)}
    {G u v w y z : List (Arc d)} {a : Arc d} {x x' : Row d} {i : Fin d}
    {s s' s₁ s₂ : Multiset (Pattern d)} {e : Pattern d}
    {A : Action d} {as : List (Action d)}
    {good ok : Row d → Prop}
    {P N : ℕ}
    {E : Band} {X : Place d}
    {δ : Row d}
    {I : Type} {D : Shorten.Slot d I} {Y : ℕ → Place d}
    {jobs : ℕ → List (Action d)} {debt : ℕ → Row d}

theorem join_below (h₁ : Below S x u M) (h₂ : Below S (x + effect u) v M) :
    Below S x (u ++ v) M := by
  intro a b he i hi
  rcases List.append_eq_append_iff.mp he with ⟨z,hz,hv⟩|⟨z,hz,-⟩
  · rw [hz,effect_append,← add_assoc]
    exact h₂ z _ hv i hi
  exact h₁ _ _ hz i hi

theorem interleave {u' v' : List (Arc d)} (h₁ : (u ++ u').Perm w) (h₂ : (v ++ v').Perm z) :
    (u ++ v ++ (u' ++ v')).Perm (w ++ z) := by
  apply Multiset.coe_eq_coe.mp
  rw [← Multiset.coe_add,← Multiset.coe_add,← Multiset.coe_add,
    ← Multiset.coe_add,← Multiset.coe_eq_coe.mpr h₁,← Multiset.coe_eq_coe.mpr h₂,
    ← Multiset.coe_add,← Multiset.coe_add]
  exact add_add_add_comm _ _ _ _

theorem removals_next (jobs : ℕ → List (Action d)) (t : ℕ) :
    removals jobs (t+1) = removals jobs t ++ (jobs t).flatMap Action.erased := by
  simp [removals,List.range_succ]

theorem Certified.total (ha : Certified E D h Y jobs debt) (ht : t ≤ h)
    (hi : i ∈ D.guard) : effect (removals jobs t) i = debt t i := by
  induction t with
  | zero => simp [removals,ha.start i hi]
  | succ t ih =>
    rw [removals_next,effect_append,ih (by omega),ha.step _ ht i hi]

theorem Chain.execute_pre (hc : Chain E D k w M Y)
    (ha : Certified E D h Y jobs debt) (ht : t ≤ h) :
    ∃ y, Walk D.graph D.base.pc y (E.pc D.base.pc w t) ∧ Legal D.guard (initial D) y ∧
      Below D.guard (initial D) y (M + 2*E.budget) ∧
      (y ++ removals jobs t).Perm (E.pre w t) := by
  induction t with
  | zero =>
    refine ⟨[],?_,?_,?_,by simp [removals]⟩
    · rw [Band.pc_zero hc.valid.1.trace]
      exact .nil _
    · exact left_legal (v := w) hc.valid.1.legal
    rintro u v he i hi
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact (hc.valid.2 [] w rfl i hi).trans (Int.ofNat_le.mpr (Nat.le_add_right ..))
  | succ t ih =>
    obtain ⟨u,hu,hl,hb,hp⟩ := ih (by omega)
    obtain ⟨v,hv,hl',hb',-,hp'⟩ := (hc.ready t).edit hc.graph.updates
      (E.trace hc.valid.1.trace _) (E.legal hc.valid.1.legal _) (E.below hc.valid.2 _)
      (ha.allowed t ht) (ha.safe t ht)
    have h : ∀ i ∈ D.guard, (E.entry (initial D) w t - debt t) i =
        (initial D + effect u) i := by
      intro i hi
      rw [Pi.sub_apply,Band.entry,Pi.add_apply,← effect_perm hp,effect_append,
        ha.total (by omega) hi,Pi.add_apply]
      omega
    refine ⟨u ++ v,hu.append hv,hl.append (hl'.increase fun i hi => (h _ hi).le),
      join_below hb (hb'.change h),?_⟩
    rw [removals_next,Band.pre_next]
    exact interleave hp hp'

theorem Chain.execute (hc : Chain E D k w M Y) (hn : w.length ≤ h*E.length)
    (ha : Certified E D h Y jobs debt) :
    ∃ y, D.valid y (M + 2*E.budget) ∧ (y ++ removals jobs h).Perm w := by
  obtain ⟨y,hy,hl,hb,hp⟩ := hc.execute_pre ha le_rfl
  rw [Band.pc_end hn] at hy
  rw [Band.pre_end hn] at hp
  refine ⟨y,⟨⟨hy,hl,?_⟩,hb⟩,hp⟩
  intro i hi
  have h := hc.valid.1.zero i hi
  rwa [← effect_perm hp,effect_append,ha.total le_rfl hi,ha.finish i hi,add_zero] at h

theorem position_chain : PositionChain := by
  intro d I E D k w M H h he hg hv hh ht hn
  obtain ⟨Y,hc⟩ := chain he hg hv hh ht
  exact ⟨Y,hc,hc.lost hn,fun _ _ => hc.execute hn.le⟩

end VASS.Ordinary.Travel.Pricing.Tiles
