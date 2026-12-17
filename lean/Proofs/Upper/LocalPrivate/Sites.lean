import Proofs.Upper.LocalPrivate.Peak
import Proofs.Upper.PrivateSites.Move
import Proofs.Upper.FailedSelection.Theorem

/-! Group private moves at repeated labels. The threshold for
an eventual placement is independent of the failed threshold. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

open Private

theorem local_sites :
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (L s B r T n : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L →
    Run G A.start A.word A.finish → (∀ i ∈ A.waiting, A.start.stock i ≤ s) → 2 ≤ r →
    n ≤ A.word.length →
    RouteProjection G A.start.pc (A.word.take n) A.waiting
      (Unraised G A.waiting A.start.pc (marking A.start) B (A.word.take n)) r →
    let X := selectionCost c r (d+1) (L+s+B)
    ∃ τ : ℕ → Fin (privateCount d L X), ∀ a b, a ≤ b → b ≤ n → τ a = τ b →
      ∀ v, Conic (fun v => ∃ k, a ≤ k ∧ k ≤ b ∧ OfferedAt G A k v) v →
        PermitsMove G A (routeCap d L X) T b v := by
  obtain ⟨c,hc⟩ := local_peaks
  refine ⟨c,?_⟩
  intro d G A L s B r T n hd hl hv hw hs hr _ hp X
  choose z hz using fun k => CutStock.state hw k
  have ht (k) : Run G (z k) (A.word.drop k) A.finish := by
    have he : Run G A.start (A.word.take k ++ A.word.drop k) A.finish := by simpa
    exact he.cut_unique (hz k)
  have hu (k) (hk : k ≤ n) : WithReturns G A.waiting A.start.pc (marking A.start)
      (A.word.take k) (guardAt G A T k) X := by
    have h : A.word.take k <+: A.word.take n := by
      simpa only [List.take_take,min_eq_left hk] using List.take_prefix k (A.word.take n)
    exact hc G A.waiting _ _ _ _ L s B r T hd hl hv (hz k).walk
      (actual (hz k) (fun _ _ => rfl)) (fun i hi => Int.ofNat_le.mpr (hs i hi)) hr
      (hp.initial h (Unraised.along h))
  have hb (k) (hk : k ≤ n) : ∀ i ∈ guardAt G A T k, (z k).stock i ≤ X := by
    intro i hi
    apply Int.ofNat_le.mp
    rw [(hz k).effect_eq]
    exact (hu k hk).1.exit i hi
  refine ⟨fun k => tag hl X (guardAt G A T k) (z k),?_⟩
  intro a b ha hbn e m hm
  obtain ⟨_,he⟩ := decode hl (ht a) (ht b) e (hb a (ha.trans hbn)) (hb b hbn)
  apply stop hl hv (hz b)
  apply Conic.trans hm
  rintro _ ⟨k,hak,hkb,ho⟩
  exact offer hl hv (hz a) (hz b) Unraised.inside (hu b hbn) he hak hkb ho

theorem local_failed : LocalFailedSelection := by
  obtain ⟨c,hc⟩ := local_sites
  obtain ⟨u,hu⟩ := Private.cap
  refine ⟨c+u+2,?_⟩
  intro d G A L s B r T n hd hl hv hw hs hr hn hp M a b ha hb m ho
  obtain ⟨τ,hτ⟩ := hc G A L s B r T n hd hl hv hw hs hr hn hp
  let X := selectionCost c r (d+1) (L+s+B)
  have hX : L ≤ X := (show L ≤ L+s+B+c by omega).trans (selectionCost.ge ..)
  obtain ⟨h₁,h₂⟩ := hu d L X hd hX
  have h₃ : elementary u X ≤ M := selectionCost.compose hr (Nat.succ_pos d) le_rfl
  obtain ⟨t,ht,hN,hc⟩ := Private.combine τ Finset.univ hτ ha hb
    (fun _ _ _ => Finset.mem_univ _) ho
  rw [Finset.card_univ,Fintype.card_fin] at hN
  exact ⟨t,ht.relax (h₁.trans h₃) le_rfl,hN.trans (h₂.trans h₃),hc⟩

end VASS.Ordinary.Raw.Terminal
