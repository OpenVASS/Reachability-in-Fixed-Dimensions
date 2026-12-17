import Proofs.Upper.OuterGroups.Chain
import Proofs.Upper.GroupProduct.Lemma
import Proofs.Upper.ThinStore.Middle

/-! Include both thin sides and keep the number of next-rank
visits independent of the number of cuts and the report size. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Chain Linear Linear.Ordered Linear.Grouping

variable {d l r L P M R E B U K X Y : ℕ} {F Z : Journey d}
  {A : Middle d} {T : Track d l} {I : Panel d l r} {H : Space d}
  {G w u v : List (Arc d)} {x y z : Config d} {f : Row d}
  {C : Finset (Stock d)} {S : Finset (Fin l)} {J V W : Finset (Fin d)}
  {s t : Chain d} {g : Fin l → Row d} {ρ : Fin l → Journey.Representatives d}

theorem Ready.enlarge (h : Ready H M s) (hm : M ≤ K) : Ready H K s := by
  induction s with
  | visit Z =>
    obtain ⟨hu,he,hd⟩ := h
    refine ⟨hu.enlarge hm,he,hd.imp_right ?_⟩
    rintro ⟨V,hv,hd,hf⟩
    exact ⟨V,hv,hd,hf.enlarge hm⟩
  | bridge x y => exact fun i => (h i).trans hm
  | join s t ih it => exact ⟨h.1,ih h.2.1,it h.2.2⟩

theorem child (h : Child F H L M s) (hf : Framed F H L) (hm : M ≤ K) :
    Ready H K s ∧ s.size ≤ 1 ∧ above (dimension H - 1) s ≤ 1 := by
  cases s with
  | visit Z =>
    obtain ⟨V,hv,hd,hu,he,hg⟩ := h
    refine ⟨⟨hu.enlarge hm,he.trans hv,.inr ⟨V,hv,hd,(hg hf).enlarge hm⟩⟩,le_rfl,?_⟩
    rw [above]
    split <;> omega
  | bridge x y =>
    change x = y at h
    subst y
    exact ⟨fun i => by simp,le_rfl,Nat.zero_le _⟩
  | join s t => exact False.elim h

theorem surround {n h : ℕ} {z : Chain d} (hf : Framed F H L)
    (hs : Surround F A H L M s t)
    (hz : Replacement F.graph A.first A.last H K n h z) :
    Replacement F.graph F.start F.finish H (K+M) (n+2) (h+2) (s.join (z.join t)) := by
  obtain ⟨hr,hn,hh⟩ := child hs.left hf (Nat.le_add_left M K)
  obtain ⟨hr',hn',hh'⟩ := child hs.right hf (Nat.le_add_left M K)
  obtain ⟨h1,h2,h3⟩ := hs.compose _ hz.represents
  refine ⟨⟨h1,hr,h2,hz.ready.enlarge (Nat.le_add_right ..),hr'⟩,h3,?_,?_⟩
  · rw [Chain.size,Chain.size]
    have := hz.leaves
    omega
  · rw [above,above]
    have := hz.high
    omega

end VASS.Ordinary.Raw.Terminal.Outer

namespace VASS.Ordinary.Raw.Terminal

theorem outer_groups : OuterGroups := by
  obtain ⟨a,ha⟩ := supported_middle
  refine ⟨a,?_⟩
  intro d l r L P U X Y M R E F A J W V T I m g C D H B Q hc hl hf hp hd hj hw hv hcut he hlen ht hr
  obtain ⟨ρ,hroute⟩ := Outer.reported_route hc hl hf hp hcut he ht hr
  obtain ⟨S,hg,hi,hcover⟩ := Journey.grouping_lemma T.visit H ρ g C (P*P)
    (L + F.graph.length*P) B hroute
  have hplan : Outer.Plan T H ρ g C P (L + F.graph.length*P) B S :=
    ⟨hroute,hg,hi,hcover⟩
  obtain ⟨z,hz⟩ := hplan.assemble ht hf hl (le_refl Q)
  obtain ⟨_,s,t,hs,_⟩ := ha F J V W H L U X Y A hd hf.used hf.space hj hw hv hcut
  have h := Outer.surround hf hs hz
  refine ⟨⟨z,hz⟩,s.join (z.join t),h.ready,h.represents,?_,h.high⟩
  exact h.leaves.trans (by omega)

end VASS.Ordinary.Raw.Terminal
