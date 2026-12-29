module

public import GSH.Wake.Piece

@[expose] public section

/-!
A verified display on the left of a frame produces a genuine
right-ready control when the frame completes.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Mixed Mixed.Geom Avoider

variable {A M V D : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {a b i j d : Nat} {F G H : Run A} {u v : Word A} {p q : Geom.Prior}
    {T : Action A M V}
    {l r l' r' : List (Run A)}
    {t t' : Geom.Tape A M D g.d}
    {y y' : Run A → Geom.Prior → D}
    {U : Panel K u T t} {V₁ : Panel K v T t'}

open Mixed.Cold
variable {I P : Type} {L : Nat} {query : Inquiry (Symbol A M D g.d) I V}
    {c : query.Reader} {ask : Wake.Request c P} {reading : c.Display}
    {y₀ : Run A → Geom.Prior → D × P}


namespace Slice

def resume (a : Slice K u F) (T : Action A M V) (y₀ : Run A → Geom.Prior → D × P)
    (H : Interface c P) (reading : c.Display) :=
  H.walk T reading (F.frame K u a.prior T (y₀ F a.prior)).emit

theorem completed (a : Slice K u F) (T : Action A M V)
    (y₀ : Run A → Geom.Prior → D × P) (ask : Wake.Request c P)
    (small : L≤80*g.base) (ok : Wake.Supported L c reading) :
    Wake.Ready L c a.shift (a.resume T y₀ (Wake.port L c ask).gate reading) := by
  rw [a.shift_eq T y₀]
  exact ok.frame T ask (a.ready.admissible.shorter small)

theorem root (a : Slice K u F) (T : Action A M V)
    (y₀ : Run A → Geom.Prior → D × P) (ask : Wake.Request c P)
    (small : L≤80*g.base) (ok : Wake.Supported L c reading) :
    Wake.Supported L c ((Wake.port L c ask).gate.walk T reading (a.left T y₀)) :=
  ok.walk T ask (a.left_well T y₀ small)

end Slice
end
end GSH.Fixture

