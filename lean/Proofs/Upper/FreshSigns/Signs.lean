import Statements.FreshSigns
import Proofs.Upper.ThinStore.Middle
import Proofs.Upper.Linear.Directions

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L s h U M B E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F : Journey d} {H K : Space d} {J V W : Finset (Fin d)} {i : Fin d}
  {A : Middle d} {C : Chunk d} {t : List (Chunk d)}

theorem silent_support (hj : Supported J H) (W : Finset (Fin d)) :
    Supported (J \ W) (silentSpace H W) := by
  rintro z ⟨hz,h₀⟩ i hi
  by_cases h : i ∈ W
  · exact h₀ _ h
  exact hj _ hz _ (fun hu => hi (Finset.mem_sdiff.mpr ⟨hu,h⟩))

namespace Fresh

def cost (d L s : ℕ) :=
  let m := minorSize d L
  m + d*m*(L+L*L) + s + 1

def cut (d L s : ℕ) := box d (d+d) (cost d L s)

theorem budget : ∃ b, ∀ d L s, d ≤ L → (d+1)*cut d L s ≤ elementary b (L+s) := by
  open Framed in
    let x (p : Data) := p.L+p.B
    have h := elementary_start x
    have hl : Bounds.Within (elementaryFamily x) Data.L := h.lower fun _ => Nat.le_add_right ..
    have hs : Bounds.Within (elementaryFamily x) Data.B := h.lower fun _ => Nat.le_add_left ..
    have hd : Bounds.Within (elementaryFamily x) Data.d := hl.lower Data.h
    have hm := ((hd.add (.const 1)).mul (hl.add (.const 1))).pow hd
    have ht := ((hm.add ((hd.mul hm).mul (hl.add (hl.mul hl)))).add hs).add (.const 1)
    obtain ⟨b,hb⟩ := (hd.add (.const 1)).mul (box_bound hd (hd.add hd) ht)
    exact ⟨b,fun d L s hd => hb ⟨d,L,s,hd⟩⟩

def Hits (H : Space d) (J W : Finset (Fin d)) (L s B : ℕ) :=
  ∀ i ∈ J \ W, ∃ a : Stocking d, Level H (L+L*L) a ∧
    (∀ j ∈ W, a j ≤ s) ∧ B < a i

theorem signs (hs : SmallSpace H L) (hb : (d+1)*cut d L s ≤ B) (h : Hits H J W L s B) :
    ∃ a : Stocking d, Linear.Bounded B a ∧
      liftMark a ∈ silentSpace H W ∧ Available (J \ W) (liftMark a) := by
  obtain ⟨A,ha,hd⟩ := small_equations _ _ hs
  have hm : Fits (cost d L s) A :=
    fun j i => (ha j i).trans (by simp only [cost];omega)
  have e := separate_hits _ A ↑W ↑(J \ W) (by simp only [cost];omega) hm
  simp only [Fintype.card_fin,Finset.mem_coe] at e
  obtain ⟨v,hv,hw,hp,hl⟩ := e (by
    intro i hi
    obtain ⟨a,he,hj,hg⟩ := h _ hi
    refine ⟨a,fun j => (level_readings hd ha he j).trans (by simp only [cost];omega),
      fun j ht => (hj j ht).trans (by simp only [cost];omega),?_⟩
    exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ (Nat.succ_pos d)).trans hb) hg)
  refine ⟨v,hl.mono ((Nat.mul_le_mul_right _ (Nat.le_succ d)).trans hb),
    ⟨(hd _).mpr (fun j => ?_),fun i hi => ?_⟩,fun i => Nat.cast_nonneg _,fun i hi => ?_⟩
  · rw [price_mark,hv j,Int.cast_zero]
  · simp [liftMark,hw i hi]
  · exact Nat.cast_pos.mpr (hp i hi)

end Fresh
end VASS.Ordinary.Raw.Terminal
