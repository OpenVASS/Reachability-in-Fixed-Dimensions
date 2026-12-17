import Proofs.Upper.Line.Middle

/-! Compress only the two shallow ends before changing the middle.
This avoids any bound on the markings of either original port. -/

namespace VASS.Ordinary.Raw.Line

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c a h : List (Arc d)} {cs : List (List (Arc d))}

open Bounds

def strip (L : ℕ) := L*(L*(L*fixed L))

theorem allowance : ∃ b, ∀ L, strip L + fixed L + strip L ≤ elementary b L := by
  have h := elementary_start (id : ℕ → ℕ)
  have hf : Within (elementaryFamily id) fixed := fixed_bound
  have hs := h.mul (h.mul (h.mul hf))
  exact (hs.add hf).add hs

theorem assemble (hl : G.length ≤ L) (hd : d ≤ L) (hv : BoundUpdates G L)
    (hg : Thin G) (hw : Run G x w y) (hr : ReachControl G y.pc x.pc)
    (hf : ∀ i, Silent G i → Floor G x i) (hb : strip L + fixed L + strip L ≤ B) :
    ∃ u c v n, shape G x.pc y.pc B u c v ∧ Run G x (u ++ copies c n ++ v) y := by
  let D := L*fixed L
  have he : G.length*(d*D) ≤ strip L := Nat.mul_le_mul hl (Nat.mul_le_mul_right _ hd)
  obtain ⟨a,r,z,ha,h₁,hr',hz⟩ := approach hg hw hr D
  have hm : a.length ≤ strip L := h₁.trans he
  rcases hz with hz|rfl
  · have hret : ReachControl G y.pc z.pc := hr.trans ⟨_,ha.walk⟩
    obtain ⟨b,s,t,hb',h₂,hs,ht⟩ := approach hg.reverse hr'.reverse (across hret) D
    have hp := hb'.reverse
    have ht' := hs.reverse
    rw [back_back] at hp ht'
    have hn : (back b).length ≤ strip L := by
      rw [back_length];rw [back_length] at h₂;exact h₂.trans he
    have hdeep : Inside G D t := by
      rcases ht with h|rfl
      · have := h.reverse
        rwa [back_back] at this
      · exact hz
    have hmid : ReachControl G t.pc z.pc :=
      ReachControl.trans ⟨_,hp.walk⟩ hret
    obtain ⟨u,c,v,n,⟨h₃,p,hu,hc,hv⟩,hw'⟩ := middle hl hv hg ht' hmid hz hdeep
      (fun i h => (hf _ h).next ha)
    refine ⟨a ++ u,c,v ++ back b,n,⟨?_,p,ha.walk.append hu,hc,hv.append hp.walk⟩,?_⟩
    · rw [List.length_append,List.length_append];omega
    · simpa only [List.append_assoc] using (ha.append hw').append hp
  · exact ⟨a,[],[],0,⟨by simp;omega,_,ha.walk,.nil _,.nil _⟩,by simpa using ha⟩

theorem single_power : SinglePower := by
  obtain ⟨b,hb⟩ := allowance
  refine ⟨b,?_⟩
  intro d J L hd hl hv hs hw he hg
  have hr := (links (x := J.start) (y := J.finish) (G := J.graph) hs).2.2
  exact assemble hl hd hv (thin hg) hw hr (fun _ => floor_of_visit hw he hr) (hb L)

end VASS.Ordinary.Raw.Line
