module

public import GSH.Assimilation.Agreement

@[expose] public section

/-! Agreement of physical offers implies payment or exact comparison
at the true next endpoint, once the earlier probes have been
matched. The two distances from the origin can be unrelated. -/
set_option autoImplicit false
namespace GSH.Assimilation
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}

open Mix.Period High
variable {a b a' b' i' j' n₂ : Nat} {w w' : Word A}
    {W : Control R} {o o' : Run A → Prior → Y} {P₀ : Pins W}
    {A₀ : Timeline T R s C L Y} {x₀ : A}
open Dispatch
variable {B₀ : Board K H Y g.d} {θ : Nat}
variable {t₀ : S.tag} {φ : H → H}
    {c₀ c₁ : Station.Calls p M V H K.n} {y₀ : Int}
variable {key key' : P.J} {name : Call p M V} {m m' v v' : Int}
    {family : Family K.n} {veto display : Int → Prop}

theorem after (h : Tail T R t u j j') :
    Same 0 (30*S.F.N) (shift (fromGap R.letter t i) (j-i:Int))
      (shift (fromGap R.letter u i') (j'-i':Int)) := by
  rw [fromGap_move,fromGap_move]
  exact fun x l _ => h.words x l

namespace Joined
variable (h : Joined F S t u i i' j j')
include h

theorem ordinary (laws : Laws T)
    (offer : S.Real (B₀.calls t i) name (fromGap R.letter t i) (F.zeta t i) family
      veto display t₀ (j-i:Int) y₀)
    (read : (B₀.calls u i').redirect (some ∘ φ)=B₀.calls t i)
    (left : S.G.left t₀ (j'-i':Int) (cut (fromGap R.letter u i') 0 (j'-i':Int)))
    (sum : (j'-i':Int)+y₀=F.zeta u i') :
    Result F S B₀ φ t u i i' (S.read t₀) := by
  have left₀ := offer.2.2.2.2.2.1.1
  have sum₀ := offer.2.2.2.2.2.2.1
  have right₀ := ((offer.2.2.2.2.2.2.2.2 _ (after (i:=i) (i':=i') (S:=S) h.tail)).1).1
  have read' := repeat_of (S:=S) left₀ left.1 right₀ sum₀ sum read
  have := S.F.toFrame.positive
  exact h.conclude laws (Assimilation.ordinary offer read' left sum (after h.tail)
    (Int.le_refl _) (by omega))

theorem extra (laws : Laws T)
    (left : PowerTrials.West (S.X.atKey key) S.B t₀ v (j-i:Int) m
      (cut (fromGap R.letter t i) 0 (j-i:Int)))
    (left' : PowerTrials.West (S.X.atKey key') S.B t₀ v' (j'-i':Int) m'
      (cut (fromGap R.letter u i') 0 (j'-i':Int)))
    (right : PowerTrials.East (S.X.atKey key) S.B t₀ y₀ m (fromGap R.letter t j))
    (right' : PowerTrials.East (S.X.atKey key') S.B t₀ y₀ m' (fromGap R.letter t j))
    (sum : v+y₀=F.zeta t i) (sum' : v'+y₀=F.zeta u i')
    (read : (B₀.calls u i').redirect (some ∘ φ)=B₀.calls t i) :
    Result F S B₀ φ t u i i' (S.read t₀) := by
  have read' := repeat_of (S:=S) left.1 left'.1 right.1.1 sum sum' read
  have := S.F.toFrame.positive
  refine h.conclude laws (Assimilation.extra left left' right right' sum sum' read'
    (by omega : 0≤10*S.F.N) ?_)
  rw [fromGap_move,fromGap_move]
  exact fun x l _ => h.tail.words x l

end Joined
end
end GSH.Assimilation
