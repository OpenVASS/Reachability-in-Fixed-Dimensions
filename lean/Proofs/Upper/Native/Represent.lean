import Proofs.Upper.Native.Distances

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {cs : List (List (Arc d))} {l : List (Loop (d+d))} {b : Loop (d+d)}

def Model (G H : List (Arc d)) (p : ℕ) (F : Finset (Fin d)) :=
  ∀ q, SameComponent G p q → ∃ r x y, Mirrors G q H r F x y

def Origin (G H : List (Arc d)) (p : ℕ) (F : Finset (Fin d)) (b : Loop (d+d)) :=
  ∃ q x y, SameComponent G p q ∧ Mirrors G q H b.base F x y ∧ b.entry = Fin.append x y

def Usable (G H : List (Arc d)) (p : ℕ) (F C : Finset (Fin d)) (b : Loop (d+d)) :=
  Origin G H p F b ∧ b.valid (H.map mirror) (twice F) (twice (F ∪ C))

theorem Origin.transfer (h : ∀ a ∈ l, Origin G H p F a) (hb : b.fromOld l) :
    Origin G H p F b := by
  obtain ⟨a,ha,he,hx,_⟩ := hb
  obtain ⟨q,x,y,hq,hm,ht⟩ := h a ha
  exact ⟨q,x,y,hq,he.symm ▸ hm,hx.trans ht⟩

theorem Model.send (h : Model G H p F) (hc : SameComponent G p q) (hw : Walk G q w q)
    (hz : Restores C w) :
    ∃ b, Usable G H p F C b ∧ ∀ i, b.gain (Fin.castAdd d i) = effect w i := by
  obtain ⟨r,x,y,hm⟩ := h q hc
  obtain ⟨v,hv,hi,he⟩ := hm.project w hw
  have hz' : Restores C v := fun i h => by rw [changes_effect he,hz i h]
  refine ⟨⟨r,Fin.append x y,v.map mirror⟩,
    ⟨⟨q,x,y,hc,hm,rfl⟩,forward_distance hv hi hz'⟩,?_⟩
  exact fun i => (effect_left v i).trans (congrFun (changes_effect he) i)

theorem Usable.pull (hb : Usable G H p F C b) :
    ∃ w, (Restores C w ∧ ∃ q, SameComponent G p q ∧ Walk G q w q) ∧
      w.length = b.word.length ∧ ∀ i, effect w i = b.gain (Fin.castAdd d i) := by
  obtain ⟨⟨q,x,y,hq,hm,he⟩,hb⟩ := hb
  unfold Loop.valid at hb
  obtain ⟨v,hv,hb'⟩ := first_walk hb.trace
  rw [← hb',he] at hb
  obtain ⟨hi,hz⟩ := back_distance hb
  obtain ⟨w,hw,hg⟩ := hm.lift _ hv hi
  refine ⟨w,⟨fun i h => by rw [changes_effect hg,hz i h],q,hq,hw⟩,?_,?_⟩
  · rw [← hb',List.length_map,changes_length hg]
  · intro i
    rw [Loop.gain,← hb',effect_left,changes_effect hg]

end VASS.Ordinary.Travel
