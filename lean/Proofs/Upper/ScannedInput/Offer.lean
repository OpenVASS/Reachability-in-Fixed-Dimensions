import Proofs.Upper.ScannedInput.Budget

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d l r P D U L M X h B E N : ℕ} {G w : List (Arc d)} {x y : Config d}
  {F : Journey d} {H : Space d} {J W V : Finset (Fin d)}
  {A : Middle d} {T : Track d l} {C : Spine d l r}
  {c : ℕ → Row d} {t : List (Site d)} {m n : List (MovementPlan d)}
  {u : List (Slice d)} {α : Stock d}

theorem Centre.offer {Q Z : ℕ}
    (hc : Centre F A H J T Q P D C c) (hd : d ≤ L) (hp : P ≤ L)
    (hf : Used F L) (hw : W ⊆ J) (hv : V ⊆ J) (ha : A.Cut F W V X h U)
    (hm : LicensedSide F.graph J F.start A.first A.left Z B E h m)
    (hn : LicensedSide (back F.graph) J F.finish A.last A.right Z B E h n)
    (hs : ScanBudget d L X B M) (hz : Z ≤ M) (hq : Q ≤ M) (he : L ≤ E) :
    ScanOffer F H J W V T P M h E
      (m.flatMap MovementPlan.sites ++ n.flatMap MovementPlan.sites) D C c := by
  refine ⟨?_,?_,hc.span,hc.graph,hc.small,hc.positive,hc.period,?_⟩
  · rw [List.length_append]
    exact (Nat.add_le_add hm.count hn.count).trans hs.count
  · intro Y hy
    apply Site.Ready.increase _ hz
    rcases List.mem_append.mp hy with h₁|h₂
    · exact hm.ready Y h₁
    · exact hn.ready Y h₂
  intro I R s H' S hs₀ hS hh hR
  have hk := ha.relax (hs.small.trans hs₀) (le_refl _) (le_refl _)
  have ht := (hs.graph hd hp hf.length hc.positive hc.period).trans hs₀
  have hL := hs.length.trans hs₀
  have hB : d*B ≤ s := (Nat.le_add_right _ _).trans (hs.count.trans hs₀)
  have hu : BoundUpdates F.graph s := fun a ha i => (hf.updates a ha i).trans hL
  obtain ⟨u,hu'⟩ := licensed_proposal _ _ _ R _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hw (hd.trans hL) hB hc.positive ht hu hS hh hk.left hm
    (fun Y hy => hR Y (List.mem_append_left _ hy))
  obtain ⟨v,hv'⟩ := licensed_proposal _ _ _ R _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hv (hd.trans hL) hB hc.positive (by rw [back_length];exact ht)
    (reverse_update hu) hS hh hk.right hn
    (fun Y hy => hR Y (List.mem_append_right _ hy))
  exact ⟨u,v,hc.insert R W V s H' S E u v (hq.trans hs₀)
    (fun a ha i => (hf.updates a ha i).trans he) hu' hv'⟩

theorem licensed_rule :
    ∃ a, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
    (J W V : Finset (Fin d)) (H : Space d) (L P X h U Z B N M E : ℕ),
    d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
    W ⊆ J → V ⊆ J → A.Cut F W V X h U → T.Realizes F.graph A.first A.middle A.last H P →
    (∃ m, LicensedSide F.graph J F.start A.first A.left Z B N h m) →
    (∃ n, LicensedSide (back F.graph) J F.finish A.last A.right Z B N h n) →
    elementary a (L+X+B) ≤ M → Z ≤ M → L+N ≤ E →
    HasScan F H J W V T P M h E := by
  obtain ⟨b,hb⟩ := scanned_panel
  obtain ⟨a,ha⟩ := scan_budget b
  refine ⟨a,?_⟩
  rintro d l F A T J W V H L P X h U Z B N M E hd hp hl hf hg hj hw hv hc ht
    ⟨m,hm⟩ ⟨n,hn⟩ hM hZ hE
  obtain ⟨r,D,C,c,hC⟩ := hb _ _ _ _ _ _ _ _ _ _ _ _ hd hp hl hf hg hj hc ht
  obtain ⟨hs,hq⟩ := ha hd hM
  exact ⟨_,r,D,C,c,hC.offer hd hp hf hw hv hc (hm.enlarge (by omega : N ≤ E))
    (hn.enlarge (by omega)) hs hZ hq (by omega)⟩

theorem staged_rule :
    ∃ a, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
    (J W V : Finset (Fin d)) (H : Space d) (L P X h U Z B N M E : ℕ),
    d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
    W ⊆ J → V ⊆ J → A.Cut F W V X h U → T.Realizes F.graph A.first A.middle A.last H P →
    (∃ m, StagedSide F.graph J F.start A.first A.left Z B N m) →
    (∃ n, StagedSide (back F.graph) J F.finish A.last A.right Z B N n) →
    elementary a (L+X+B) ≤ M → Z ≤ M → L+N ≤ E →
    HasScan F H J W V T P M h E := by
  obtain ⟨a,ha⟩ := licensed_rule
  refine ⟨a,?_⟩
  rintro d l F A T J W V H L P X h U Z B N M E hd hp hl hf hg hj hw hv hc ht
    ⟨m,hm⟩ ⟨n,hn⟩
  exact ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hp hl hf hg hj hw hv hc ht
    ⟨m,hm.licensed hc.left⟩ ⟨n,hn.licensed hc.right⟩

theorem offer_rule :
    ∃ a, ∀ {d l : ℕ} (F : Journey d) (A : Middle d) (T : Track d l)
    (J W V : Finset (Fin d)) (H : Space d) (L P X h U B N M E : ℕ),
    d ≤ L → P ≤ L → l ≤ L+1 → Used F L → cycleSpace F.graph ≤ H → Supported J H →
    W ⊆ J → V ⊆ J → A.Cut F W V X h U → T.Realizes F.graph A.first A.middle A.last H P →
    (∃ m, SideStock F.graph J F.start A.first A.left L B N m) →
    (∃ n, SideStock (back F.graph) J F.finish A.last A.right L B N n) →
    elementary a (L+X+B) ≤ M → L+N ≤ E →
    HasScan F H J W V T P M h E := by
  obtain ⟨a,ha⟩ := staged_rule
  refine ⟨a,?_⟩
  rintro d l F A T J W V H L P X h U B N M E hd hp hl hf hg hj hw hv hc ht
    ⟨m,hm⟩ ⟨n,hn⟩ hM hE
  have hz : L ≤ M := by have := elementary_ge a (L+X+B);omega
  exact ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hp hl hf hg hj hw hv hc ht
    ⟨m,hm.staged hc.left⟩ ⟨n,hn.staged hc.right⟩ hM hz hE

theorem scanned_input : ScannedInput := by
  obtain ⟨a,ha⟩ := offer_rule
  refine ⟨a,?_⟩
  intro d l F A T J W V H L P X h U B N hd hp hl hf hg hj hw hv hc ht hm hn
  exact ha _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hp hl hf hg hj hw hv hc ht hm hn
    (le_refl _) (le_refl _)

end VASS.Ordinary.Raw.Terminal
