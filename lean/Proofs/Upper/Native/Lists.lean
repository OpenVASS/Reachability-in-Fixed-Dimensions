import Proofs.Upper.Native.Represent
import Proofs.Upper.UniformGain.Gain

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {cs : List (List (Arc d))} {l : List (Loop (d+d))} {b : Loop (d+d)}

theorem Model.forward (h : Model G H p F)
    (hcs : ∀ w ∈ cs, Restores C w ∧ ∃ q, SameComponent G p q ∧ Walk G q w q) :
    ∃ l : List (Loop (d+d)), (∀ a ∈ l, Usable G H p F C a) ∧
      ∀ i, effect (l.map Loop.word).flatten (Fin.castAdd d i) = effect cs.flatten i := by
  induction cs with
  | nil => exact ⟨[],by simp,fun _ => by simp⟩
  | cons w cs ih =>
    obtain ⟨hz,q,hq,hw⟩ := hcs w List.mem_cons_self
    obtain ⟨b,hb,he⟩ := h.send hq hw hz
    obtain ⟨l,hl,ht⟩ := ih fun _ ha => hcs _ (List.mem_cons_of_mem _ ha)
    refine ⟨b::l,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hb
      · exact hl _ ha
    · intro i
      rw [List.map_cons,List.flatten_cons,List.flatten_cons,effect_append,effect_append,ht]
      exact congrArg (· + effect cs.flatten i) (he i)

theorem pull_list (hl : ∀ a ∈ l, Usable G H p F C a) :
    ∃ cs : List (List (Arc d)),
      (∀ w ∈ cs, Restores C w ∧ ∃ q, SameComponent G p q ∧ Walk G q w q) ∧
      cs.flatten.length = (l.map Loop.word).flatten.length ∧ cs.length = l.length ∧
      ∀ i, effect cs.flatten i = effect (l.map Loop.word).flatten (Fin.castAdd d i) := by
  induction l with
  | nil => exact ⟨[],by simp,rfl,rfl,fun i => by simp⟩
  | cons a l ih =>
    obtain ⟨w,hw,hn,he⟩ := (hl a List.mem_cons_self).pull
    obtain ⟨cs,hc,ht,hs,hf⟩ := ih fun _ h => hl _ (List.mem_cons_of_mem _ h)
    refine ⟨w::cs,?_,?_,congrArg Nat.succ hs,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact hw
      · exact hc _ hv
    · rw [List.map_cons,List.flatten_cons,List.flatten_cons,List.length_append,
        List.length_append,ht,hn]
    · intro i
      rw [List.map_cons,List.flatten_cons,List.flatten_cons,effect_append,effect_append,hf,he]
      rfl

theorem product_gain : ProductGain := by
  rintro d G p L V C U h ⟨cs,hcs,hg⟩
  obtain ⟨H,F,hl,hv,hm⟩ := h p
  obtain ⟨l,ha,he⟩ := Model.forward hm hcs
  have hp : Linear.positiveSum Loop.gain (U.image (Fin.castAdd d)) l := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [← gain_sum,he];exact hg j hj
  obtain ⟨u,hu,ht,hb⟩ := uniform_gain (H.map mirror) (twice F) (twice (F ∪ C)) _ L V l
    (by simpa using hl) (mirror_bound hv) (twice_mono Finset.subset_union_left)
    (fun a h => (ha _ h).2) hp
  have hr (a) (ha' : a ∈ u) : Usable G H p F C a :=
    ⟨Origin.transfer (fun b h => (ha b h).1) (hu a ha').2,(hu a ha').1⟩
  obtain ⟨v,hs,hn,hc,he'⟩ := pull_list hr
  refine ⟨v,⟨hs,fun i hi => ?_⟩,by rw [hn,hc];exact hb⟩
  rw [he',gain_sum]
  exact ht _ (Finset.mem_image_of_mem _ hi)

end VASS.Ordinary.Travel
