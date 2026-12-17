import Proofs.Upper.VisitRule.Floors
import Proofs.Upper.Entrance.Cut

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

open Travel

variable {A : End d}

def clip (b : ℕ) (x : Config d) : Stocking d := fun i => min (x.stock i) (2*b*b)

theorem relax (hw : w ⊆ G) (hl : w.length ≤ 2*b) (hv : BoundUpdates G b)
    (h : Legal S (stocks x) w) {a : Stocking d} (ha : ∀ i, clip b x i ≤ a i) :
    Legal S (stocks (atStock x a)) w := by
  rintro u v rfl i hi
  have hf := h _ _ rfl i hi
  have he := (effect_bound (List.append_subset.mp hw).1 i b (fun _ he => hv _ he i)).trans
    (Nat.mul_le_mul_right b (show u.length ≤ 2*b by rw [List.length_append] at hl;omega))
  have hm := ha i
  unfold clip at hm
  change 0 ≤ (a i : ℤ) + effect u i
  unfold stocks at hf
  omega

theorem Affordable.relax (h : Affordable G S x A) (hp : Prepared G S x.pc b A)
    (hl : G.length ≤ b) (hv : BoundUpdates G b) (hr : ∀ i ∉ S, Silent G i)
    {a : Stocking d} (ha : ∀ i, clip b x i ≤ a i) :
    Affordable G S (atStock x a) A := by
  have hg : Legal A.small (stocks x) A.access :=
    fun u v e i hi => h.2.1 u v e i (hp.live hi)
  have hs : Legal A.small (stocks x + effect A.access) A.gain := h.2.2
  have ht := hp.access.append hp.gain
  have hm : (A.access ++ A.gain).length ≤ 2*b := by
    rw [List.length_append,two_mul]
    exact Nat.add_le_add hp.first hp.second
  have hc := Raw.relax ht.subset hm hv (hg.append hs) ha
  refine ⟨fun i hi => floor_clip (h.1 _ hi) (hr _ hi) hl hv (ha _),
    Raw.relax hp.access.subset ?_ hv h.2.1 ha,(legal_cut hc).2⟩
  exact hp.first.trans (by omega)

theorem Prepared.mono (h : Prepared G S p b A) (hb : b ≤ B) : Prepared G S p B A :=
  ⟨h.access,h.gain,h.first.trans hb,h.second.trans hb,h.live,h.grows⟩

theorem Port.mono (h : Port G S x b T) (hb : b ≤ B) : Port G S x B T := by
  obtain ⟨A,ha,he,hm⟩ := h
  exact ⟨A,ha.mono hb,he,hm⟩

end VASS.Ordinary.Raw
