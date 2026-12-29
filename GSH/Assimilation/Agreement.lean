module

public import GSH.Assimilation.Passage
public import GSH.Assimilation.Outcome

@[expose] public section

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

def view (F : Almanac T R s C L Y) (S : Station K P) (B₀ : Board K H Y g.d)
    (t : Tape A M Y g.d) (i j : Nat) :=
  S.result (B₀.calls t i) (fromGap R.letter t i) (F.zeta t i) ((j-i:Int)+10*S.F.N)

def Result (F : Almanac T R s C L Y) (S : Station K P) (B₀ : Board K H Y g.d)
    (φ : H → H) (t u : Tape A M Y g.d) (i i' : Nat) (name : Call p M V) :=
  Outcome T name φ (total F t i) (total F u i') (F.steady S B₀ t i) (F.steady S B₀ u i')

structure Joined (F : Almanac T R s C L Y) (S : Station K P) (t u : Tape A M Y g.d)
    (i i' j j' : Nat) : Prop where
  known : Plain F S t i j
  other : Plain F S u i' j'
  past : (F.line t).next i+j'=(F.line u).next i'+j
  tail : Tail T R t u j j'

namespace Joined
variable (h : Joined F S t u i i' j j')
include h

theorem next :
    ∃ n, (F.line t).next i=j+n ∧ (F.line u).next i'=j'+n ∧ apron S≤n := by
  have := h.known.stop
  have := h.past
  exact ⟨_,(Nat.add_sub_of_le (show j≤(F.line t).next i by omega)).symm,by omega,by omega⟩

theorem literal :
    block T (fromGap R.letter t i) ((j-i:Int)+10*S.F.N) (elapsed F t i)=
    block T (fromGap R.letter u i') ((j'-i':Int)+10*S.F.N) (elapsed F u i') := by
  obtain ⟨n,e,k,le⟩ := h.next
  have a := F.inside h.known.active.1 h.known.active.2.2.2.1
  have b := F.inside h.other.active.1 h.other.active.2.2.2.1
  have := S.F.toFrame.positive
  have pos : (apron S:Int)=10*S.F.N := by unfold apron;omega
  have lit := plain_tail (R:=R) h.tail.words le (by omega) (by omega)
  rw [elapsed,elapsed,e,k,show (j-i:Int)+10*S.F.N=↑(j+apron S)-(i:Int) by omega,
    show (j'-i':Int)+10*S.F.N=↑(j'+apron S)-(i':Int) by omega,
    after_join _ (by omega) (by omega),after_join _ (by omega) (by omega),lit]

theorem entire (laws : Laws T)
    (eq : block T (fromGap R.letter t i) 0 ((j-i:Int)+10*S.F.N)=
      block T (fromGap R.letter u i') 0 ((j'-i':Int)+10*S.F.N)) :
    total F t i=total F u i' := by
  obtain ⟨n,e,k,le⟩ := h.next
  have := S.F.toFrame.positive
  have := h.known.start
  have := h.other.start
  have pos : (apron S:Int)=10*S.F.N := by unfold apron;omega
  rw [total,total,e,k,between_prod laws t (j:=j+apron S) (by omega) (by omega),
    between_prod laws u (j:=j'+apron S) (by omega) (by omega),h.tail.product _ _ (by omega) le,
    h.known.free.literal laws (by omega),h.other.free.literal laws (by omega),
    show (↑(j+apron S)-(i:Int))=(j-i:Int)+10*S.F.N by omega,
    show (↑(j'+apron S)-(i':Int))=(j'-i':Int)+10*S.F.N by omega,eq]

theorem conclude (laws : Laws T)
    (report : Complies S t₀ φ (view F S B₀ t i j) (view F S B₀ u i' j')) :
    Result F S B₀ φ t u i i' (S.read t₀) := by
  rw [Result,issued h.known.active,issued h.other.active]
  have := h.known.start
  have := h.other.start
  have := h.known.stop
  have := h.other.stop
  have := S.F.toFrame.positive
  have := S.F.level (Nat.le_refl K.n)
  unfold apron at *
  exact report.splice (by omega) (by omega) (by unfold elapsed;omega)
    (by unfold elapsed;omega) h.literal (h.entire laws)

end Joined
end
end GSH.Assimilation
