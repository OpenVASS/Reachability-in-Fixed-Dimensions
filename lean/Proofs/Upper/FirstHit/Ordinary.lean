import Proofs.Upper.FirstHit.Scale

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {b f g₁ g₂ : Row d}
variable {H N O W : ℕ}
variable {s : ℕ} {b' : Row d}

namespace First

def Able (d l z W n : ℕ) :=
  ∀ (G : List (Arc d)) (p q N X H : ℕ) (S I : Finset (Fin d))
    (x b : Row d) (w : List (Arc d)),
    2 ≤ N → G.length ≤ N → BoundUpdates G N → Native G l z → S.card ≤ n →
    Peak N X W ≤ H → (∀ i ∈ S, x i ≤ X) → (∀ i ∈ S, b i ≤ N) →
    Relaxed G p q S I x b w H →
    ∃ g, SectionPlan G p q S I x b g w H (2^N) W (N^W)

theorem paid_walk (hp : (Limits.levels d l z d).Bounded W) (hN : 2 ≤ N)
    (hl : G.length ≤ N) (hv : BoundUpdates G N) (hn : Native G l z)
    (hx : ∀ i ∈ S, x i ≤ X) (hb : ∀ i ∈ S, b i ≤ N)
    (h : Comparison G p q S I x b w (Peak N X W)) (ht : T ≤ 2^N) :
    ∃ g, Capped G p q S I x b g T W (N^W) := by
  have hd : S.card ≤ d := (Finset.card_le_univ _).trans (Fintype.card_fin d).le
  obtain ⟨g,hg⟩ := small_entrance d l z G p q N X S I x b w hl hv hn hd hx hb
    (h.mono ((hp.2 N hN).2 X))
  exact ⟨g,hg.mono h.inside ht hp.1 (hp.2 _ hN).1⟩

theorem last (hp : (Limits.levels d l z d).Bounded W) (hN : 2 ≤ N)
    (hl : G.length ≤ N) (hv : BoundUpdates G N) (hn : Native G l z)
    (hx : ∀ i ∈ S, x i ≤ X) (hb : ∀ i ∈ S, b i ≤ N) (h : Relaxed G p q S I x b w H)
    (he : ∀ i ∈ S, ¬Reaches x w i H) :
    ∃ g, SectionPlan G p q S I x b g w H (2^N) W (N^W) := by
  obtain ⟨g,hg⟩ := paid_walk hp hN hl hv hn hx hb (h.ordinary he _) le_rfl
  exact ⟨g,.last hg h.walk he⟩

theorem initial (hp : (Limits.levels d l z d).Bounded W) : Able d l z W 0 := by
  intro G p q N X H S I x b w hN hl hv hn hs _ hx hb h
  apply last hp hN hl hv hn hx hb h
  intro i hi
  have := Finset.card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  omega

theorem shorten (hp : (Limits.levels d l z d).Bounded W) (hN : 2 ≤ N)
    (hl : G.length ≤ N) (hv : BoundUpdates G N) (hn : Native G l z)
    (hx : ∀ i ∈ S, x i ≤ X) (hu : U ⊆ S) (hw : Walk G p u r)
    (he : Legal S x u) (ht : ∀ i ∈ U, Reaches x u i (threshold W N X)) :
    ∃ g, Capped G p r S U x (clip (x + effect u) (N^W)) g
      (request W (N^W) N 0 (2^N)) W ((size W N)^W) := by
  have hm := size_ge W N
  exact paid_walk hp (hN.trans hm) (hl.trans hm)
    (fun a ha i => (hv a ha i).trans hm) hn hx
    (fun _ _ => (min_le_right ..).trans (Int.ofNat_le.mpr (extra_le W N)))
    ⟨hw,he,fun _ _ => min_le_left ..,hu,ht⟩ (request_le ..)

end First
end VASS.Ordinary.Travel
