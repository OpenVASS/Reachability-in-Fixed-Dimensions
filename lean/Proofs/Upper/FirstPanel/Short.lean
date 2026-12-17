import Proofs.Upper.FirstPanel.Columns
import Proofs.Upper.Access.Residue

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d l r n b s p q L B D : ℕ} {G w u v : List (Arc d)} {J : Finset (Fin d)}
  {F : Fin l → Journey d} {Z : Fin (l+1) → ℕ} {t : Fin l → List (Arc d)}
  {A : Spine d l r}


namespace MiddleData

def cap (L : ℕ) := minorSize L (L*L)

structure Sizes (L B : ℕ) : Prop where
  size : L ≤ B
  pos : 1 ≤ B
  count : (L+1)^L ≤ B
  minor : cap L ≤ B
  tours : L*(2*L+1) ≤ B
  paths : L*(cap L)^L ≤ B

theorem sizes : ∃ a, ∀ L, Sizes L (elementary a L) := by
  open Bounds in
    have h := elementary_start (id : ℕ → ℕ)
    have t := h.add (.const 1)
    have m := (t.mul ((h.mul h).add (.const 1))).pow h
    obtain ⟨a,ha⟩ := (((t.add (t.pow h)).add m).add
      (h.mul (((Bounds.Within.const 2).mul h).add (.const 1)))).add (h.mul (m.pow h))
    refine ⟨a,fun L => ?_⟩
    have hb : L+1+(L+1)^L+cap L+L*(2*L+1)+L*(cap L)^L ≤ elementary a L := ha L
    constructor <;> omega

theorem cap_le (h : d ≤ L) : minorSize d (L*L) ≤ cap L :=
  (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ h)) d).trans
    (Nat.pow_le_pow_right (by positivity) h)

theorem shorten (h : MiddleData G J F Z t L) (hs : Sizes L B) (hd : 0 < D)
    (hm : D ≤ cap L) (k : Fin l) :
    ∃ w, Walk G (Z k.castSucc) w (Z k.succ) ∧ w.length ≤ B ∧
      ∀ i, (D : ℤ) ∣ effect (t k) i - effect w i := by
  let Q := (G.map Arc.src).toFinset
  have hq : Q.card ≤ L := (List.toFinset_card_le _).trans ((List.length_map ..).le.trans h.length)
  obtain ⟨u,hu,hl,he⟩ := Access.shorten G Q D hd
    (fun _ ha => List.mem_toFinset.mpr (List.mem_map_of_mem ha)) _ _ _ (h.paths k)
  exact ⟨u,hu,hl.trans ((Nat.mul_le_mul hq
    ((Nat.pow_le_pow_right hd h.dim).trans (Nat.pow_le_pow_left hm _))).trans hs.paths),
    fun i => Int.modEq_iff_dvd.mp (he i)⟩

end MiddleData
end VASS.Ordinary.Raw.Terminal
