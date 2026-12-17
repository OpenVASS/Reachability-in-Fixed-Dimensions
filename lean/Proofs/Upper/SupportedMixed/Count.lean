import Proofs.Upper.SupportedMixed.Motion
import Proofs.Upper.SupportedMixed.Names
import Proofs.Upper.Mixed.Count

/-! Count the visits by injecting bridge sources into a common finite
set. At a narrow control, equal residues force equal physical readings.
At the other controls, equal exchange labels allow communication. -/

namespace VASS.Ordinary.Raw.Terminal.Support

open Plane Store Exchange Linear Linear.Ordered
variable {d p q r b t L M N T B Q K n m E : ℕ} {G H W R w u v c : List (Arc d)}
    {x y z : Config d} {i j : Fin d} {a e : Arc d} {X Y Z : Row d}
    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

theorem equivalent (hs : Supported J)
    (hv : BoundUpdates J.graph L) (hx : J.start.stock i ≤ K)
    (hy : Point J i K y) (hz : Point J i K z)
    (hb : y.stock i ≤ B) (hd : z.stock i ≤ B) (hk : B+M*L ≤ K)
    (hp : control K y.pc = control K z.pc)
    (h₃ : Sample J (control K y.pc) y.stock) (h₄ : Sample J (control K z.pc) z.stock)
    {a : Label d E (M*L) M}
    (h₁ : Labels J i K E (M*L) M y a) (h₂ : Labels J i K E (M*L) M z a) :
    SameComponent (trim J.graph J.start i K) y.pc z.pc := by
  rcases a with v | a
  · obtain ⟨hn,he⟩ := h₁
    rw [← hp] at h₄
    have := hn _ _ h₃ h₄
    have := hn _ _ h₄ h₃
    have hm : Nat.ModEq (E+1) (y.stock i) (z.stock i) := he.trans h₂.2.symm
    have he := hm.eq_of_abs_lt (by rw [abs_lt]; omega)
    have e : y.pc = z.pc := Store.ext hp (by rw [hy.valid hx,hz.valid hx,he])
    rw [e]
    exact .self _ _
  exact same hs hv hx hy hz hb hd hk hp (a := a) h₁ h₂

def visits (L E : ℕ) := L * (E+1) + count L

theorem visits_le (hs : Supported J)
    (hd : d ≤ L) (hl : J.graph.length ≤ L) (hv : BoundUpdates J.graph L)
    (hi : LocalMotion J i E) (heq : w.map (project K) = J.word) (hx : J.start.stock i ≤ K)
    (hk : B + radius L*L ≤ K)
    (hw : Run (trim J.graph J.start i K) (up i K J.start) w y)
    (hb : Limited (trim J.graph J.start i K) (up i K J.start) w i B)
    (hr : ComponentRoute (trim J.graph J.start i K) (up i K J.start) w y js bs) :
    js.length ≤ visits L E := by
  classical
  let Q := (J.graph.map Arc.src).toFinset
  let M := radius L
  let S := bs.toFinset
  have h (a : ↥S) :
      ∃ z, ∃ k : Label d E (M*L) M, Point J i K z ∧ z.pc = a.val.src ∧
        z.stock i ≤ B ∧ control K z.pc ∈ Q ∧ Sample J (control K z.pc) z.stock ∧
          Labels J i K E (M*L) M z k := by
    have ha := List.mem_toFinset.mp a.property
    obtain ⟨s,t,z,eq,hu,hp⟩ := bridge_source hw (hr.itinerary.bridges ha)
    have he : project K a.val ∈ J.graph := (edge_facts (trim_sub (hr.bridges ha))).1
    have hc : (project K a.val).src = control K z.pc := by rw [hp];rfl
    obtain ⟨k,hn⟩ := label hl hv hi K (M*L) z
    exact ⟨z,k,⟨_,hu.mono trim_sub⟩,hp,hb _ _ _ eq hu,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,he,hc⟩),sample hx heq eq hu,hn⟩
  choose z k hz hp hb' hc hsamp hn using h
  let key : ↥S → ↥Q × Label d E (M*L) M := fun a => (⟨_,hc a⟩,k a)
  have hinj : Function.Injective key := by
    intro a b e
    have ht : control K (z a).pc = control K (z b).pc := congrArg (fun x => x.1.val) e
    have he : k a = k b := congrArg Prod.snd e
    have hm := equivalent hs hv hx (hz a) (hz b) (hb' a) (hb' b) hk ht
      (hsamp a) (hsamp b) (hn a) (he.symm ▸ hn b)
    rw [hp,hp] at hm
    have ha := List.mem_toFinset.mp a.property
    have hb := List.mem_toFinset.mp b.property
    exact Subtype.ext (bridge_eq hw.walk (hr.itinerary.bridges ha) (hr.itinerary.bridges hb)
      (hr.separates _ ha) (hr.separates _ hb) hm)
  have ht := Fintype.card_le_of_injective key hinj
  simp only [Label,Name,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,
    S,List.toFinset_card_of_nodup hr.distinct] at ht
  have hq : Q.card ≤ J.graph.length := by simpa [Q] using List.toFinset_card_le (J.graph.map Arc.src)
  rw [hr.length]
  unfold visits count
  rw [← Nat.add_assoc,← Nat.mul_add]
  exact Nat.succ_le_succ (ht.trans (Nat.mul_le_mul (hq.trans hl)
    (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_right _ hd) le_rfl))))

end VASS.Ordinary.Raw.Terminal.Support
