module

public import GSH.Mix.GridAngle

@[expose] public section

/-!
Deep translations and near-origin queries on a program with the
scales used in §11.5. Period searches are on the structural letter
line, so the pure condition is literal agreement including the
marker alphabet.
-/

set_option autoImplicit false
namespace GSH.Mix.Tiles
open GSH.Mix.Period GSH.Mix.Runs GSH.Mix.Microscopic

variable {A : Type} {f h : Int → A} {P B K H g q p r c l x j o : Int}
    {signals : List Int}

def Keys (f : Int → A) (signals : List Int) (g : Int) :=
  ∀ z, z ∈ signals → ∀ q, 0<q → q<g → ¬ Local (z+40*g) (z+60*g) q f

theorem no_signal (keys : Keys f signals g) (pure : Same l r f h)
    (per : Periodic q h) (pq : 0<q) (small : q<g)
    {z : Int} (early : l≤z+40*g) (late : z+60*g≤r) : z ∉ signals := by
  intro mem
  apply keys z mem q pq small
  intro i a b
  rw [pure _ (by omega) (by omega),pure i (by omega) (by omega),per]

namespace Program
variable (a : Program P B)

theorem pure_translation (keys : Keys f signals g) (pure : Same l r f h)
    (per : Periodic q h) (pq : 0<q) (small : q<g)
    (lag : a.delay=5*H) (lead : a.lead≤g)
    (pH : 0<H) (offset : l≤p+H)
    (right : p+K+5*H+j*a.S+61*g≤r) (shift : 0≤j*a.S) (o : Int) :
    ∀ x, p-H≤x → x≤p+K+5*H →
       a.run o signals (x+j*a.S)=(a.run o signals x).move (j*a.S) := by
  apply a.window o shift
  intro z mem first last
  exact no_signal keys pure per pq small (by omega) (by omega) mem

theorem deep (keys : Keys f signals g) (pure : Same l r f h)
    (per : Periodic q h) (pq : 0<q) (small : q<g)
    (lag : a.delay=50*P) (lead : a.lead≤g) (separation : 10000*P≤g)
    (offset : l≤p+10*P) (atCut : p+j*a.S≤c)
    (right : c+100*g≤r) (shift : 0≤j*a.S) (o : Int) :
    ∀ x, p-10*P≤x → x≤p+10000*P+50*P →
       a.run o signals (x+j*a.S)=(a.run o signals x).move (j*a.S) := by
  have pp := a.size.positive
  intro x lo hi
  exact a.pure_translation (p:=p) (K:=10000*P) (H:=10*P)
    keys pure per pq small (by omega) lead (by omega) offset (by omega) shift o x lo (by omega)

/-- A future site certified by a past reset resolves the entire
earlier neighborhood. Its later continuation is immaterial. -/
theorem through_site {R Δ site z : Int} {prior tail tail' : List Int}
    (lag : a.delay=50*P) (lead : a.lead≤g) (unseen : g≤R)
    (separation : 10000*P≤g)
    (spaced : ∀ v, v ∈ prior → v+g≤z)
    (late : p+Δ+299*R≤site) (witness : site-Δ-4*R≤z)
    (read : x≤p+10000*P+100*P) (o o' : Int) :
    a.run o (prior++z::tail) x=a.run o' (prior++z::tail') x := by
  have := a.size.positive
  apply a.fixed
  · intro v hv
    have := spaced _ hv
    omega
  · omega

theorem from_cut (lag : a.delay=50*P)
    (sorted : signals.Pairwise (· < ·)) (near : c-P≤x) :
    ∃ known : List Int, (∀ z, z ∈ known → c≤z) ∧
      a.run o signals x=a.run o known x := by
  have pos := a.size.positive
  refine ⟨signals.filter (fun z => decide (x+a.delay<z)),?_,a.right sorted o x⟩
  intro z hz
  have := of_decide_eq_true (List.mem_filter.mp hz).2
  omega

end Program
end GSH.Mix.Tiles
