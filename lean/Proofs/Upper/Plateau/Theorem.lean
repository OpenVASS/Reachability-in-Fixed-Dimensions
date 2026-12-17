import Proofs.Upper.Plateau.Back
import Proofs.Upper.Plateau.Shift

/-! Both advances use the old entrance of their own share. The forward
share is the reciprocal of one plus the liability at the reverse cut. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}

namespace Shelf

variable {G : ℕ} {ms : List X}


open Ordinary

theorem size (a : ℕ) : ∃ c, ∀ d n M : ℕ,
    let E := elementary a (d+n+M)
    let G := E*E*2^d
    G*(n*G+1)+2 ≤ elementary c (d+n+M) := by
  let x (i : ℕ × ℕ × ℕ) := i.1 + i.2.1 + i.2.2
  have hs := elementary_start x
  have hd : Bounds.Within (elementaryFamily x) (fun i => i.1) :=
    hs.lower fun i => by unfold x; omega
  have hn : Bounds.Within (elementaryFamily x) (fun i => i.2.1) :=
    hs.lower fun i => by unfold x; omega
  have he : Bounds.Within (elementaryFamily x) (fun i => elementary a (x i)) :=
    ⟨a,fun _ => le_rfl⟩
  have hg := (he.mul he).mul ((Bounds.Within.const 2).pow hd)
  obtain ⟨c,hc⟩ := (hg.mul ((hn.mul hg).add (.const 1))).add (.const 2)
  exact ⟨c,fun d n M => hc (d,n,M)⟩

theorem raise (hf : Front d n M G) (hE : G*(n*G+1) ≤ E)
    (hm : SmallColumns C M) (hn : cs.length ≤ n)
    (hs : Greedy.Uses f S cs) (hd : Greedy.Complete f S T.card ds)
    (hms : Greedy.Full f S ms) (he : Greedy.Complete f S T.card es)
    (ha : Assigned f C cs p) (hp : Paid T x p) :
    ∃ r t u s, Assigned f C ds r ∧ Assigned f C cs t ∧
      Assigned f C ms u ∧ Assigned f C es s ∧ Paid T x (r++t++u++s) ∧
      Preserves p (r++t++u++s) ∧
      ∀ i ∈ T, ∀ v, v <+: p → ∀ w, w <+: t++u →
        x i + v.sum i ≤ E * ((x+r.sum) i + w.sum i) := by
  obtain ⟨r,t,h,hg⟩ := hf f S C T cs ds x p hm hn hs hd ha hp
  obtain ⟨q,s,hq,hs',hq',hs₀,hb⟩ := back hf hm hn hs he ha hp
  obtain ⟨u,hu,hu'⟩ := h.late.relocate hs hms
  let H := (n:ℝ)*G+1
  let α := 1/H
  let β := α*((n:ℝ)*G)
  have hH : 0 < H := by unfold H; positivity
  have hα : 0 ≤ α := by unfold α; positivity
  have hβ : 0 ≤ β := by unfold β; positivity
  have heq : α*H = 1 := div_mul_cancel₀ _ hH.ne'
  have hsum : α+β=1 := by
    unfold H at heq
    rw [mul_add,mul_one,add_comm] at heq
    exact heq
  have hc (i) (hi : i ∈ T) : α * expense p i ≤ β * (x+q.sum) i := by
    unfold β
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb i hi) hα
  obtain ⟨hpaid,hl⟩ := shift h hq' hu' hα hβ hsum hc
  have ho := h.preserve.trans ((Preserves.refl r).append hu')
  refine ⟨_,_,_,_,h.early.scale hα,hq.scale hβ,hu.scale hα,hs'.scale hβ,hpaid,
    mix_preserves ho hs₀ hα hβ hsum,?_⟩
  intro i hi v hv w hw
  apply (hg i hi v hv).trans
  have hle : (G:ℝ)*H ≤ E := by unfold H; exact_mod_cast hE
  apply le_trans _ (mul_le_mul_of_nonneg_left (hl i hi w hw) (Nat.cast_nonneg E))
  calc
    (G:ℝ) * (x+r.sum) i = ((G:ℝ)*H)*(α * (x+r.sum) i) := by
      rw [← mul_assoc, mul_assoc (G:ℝ) H α, mul_comm H α, heq, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (mul_nonneg hα (h.supply.finish hi))

end Shelf

theorem plateau : Plateau := by
  obtain ⟨a,ha⟩ := Shelf.front
  obtain ⟨c,hc⟩ := Shelf.size a
  refine ⟨c,fun d n M => ?_⟩
  intro E
  refine ⟨(Nat.le_add_left ..).trans (hc d n M),?_⟩
  intro X I f S C T cs ds ms es x p
  exact Shelf.raise (ha d n M).2 ((Nat.le_add_right ..).trans (hc d n M))

end VASS.Linear.Ledger
