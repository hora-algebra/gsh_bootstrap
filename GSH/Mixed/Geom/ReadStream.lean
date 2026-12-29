module

public import GSH.Mixed.Geom.RawOrder

@[expose] public section

/-! Arbitrary payloads on completed panels.  If the actual
payloads are shared up to a pending position, the whole
ordered input there is fixed, including all stamp orders. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k h : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}

def VisiblePanel (K : Control R) (a b : Nat) (F : Run α) : Prop :=
  (a=0 ∨ a<F.lo) ∧ F.stop R+K.look≤b

def SameValues (K : Control R) (w : Word α) (y y' : Run α → Prior → D)
    (a b : Nat) : Prop :=
  ∀ F p, F.Ready K w p → VisiblePanel K a b F → a≤p.out → y F p=y' F p

namespace Fragment
variable (u : Fragment R w w' a b)
include u

theorem same_stream (values : SameValues K w y y' a b) (valid : K.Valid w p l)
    (first : a≤p.out) (known : ∀ F∈l, VisiblePanel K a b F) (T : Action α M V) :
    K.next w p l=K.next w' p l ∧
      K.stream w T y p l=K.stream w' T y' p l := by
  induction valid with
  | nil => exact ⟨rfl,rfl⟩
  | @cons p F l h _ ih =>
    have visible := known F List.mem_cons_self
    have rest : a≤(F.after K w p).out := by
      change a≤F.output K w p
      have := h.early
      omega
    obtain ⟨prior,tail⟩ := ih rest (fun G mem => known G (List.mem_cons_of_mem _ mem))
    have step := u.step h visible.1 visible.2 first (values _ _ h visible first) T
    simp only [Control.next,Control.stream,prior,step,tail,true_and,←u.after h.run visible.1 visible.2 p]

theorem same_interval (values : SameValues K w y y' a b) (valid : K.Valid w p l)
    (first : a≤p.out) (known : ∀ F∈l, VisiblePanel K a b F)
    (last : (K.next w p l).out≤i) (range : i≤b) (T : Action α M V) :
    K.next w p l=K.next w' p l ∧
      K.interval w T y p l i=K.interval w' T y' p l i := by
  obtain ⟨prior,tail⟩ := u.same_stream values valid first known T
  refine ⟨prior,?_⟩
  rw [Control.interval,Control.interval,tail,←prior,
    u.raw (Nat.le_trans first valid.increasing) last range]

omit u in
theorem earlier (split : K.runs w=l++F::r) (room : F.lo+g.base≤b) :
    ∀ G∈l, VisiblePanel K 0 b G := by
  intro G mem
  have := Control.beside split mem
  have := K.look_size
  exact ⟨Or.inl rfl,by omega⟩

theorem phase (f : F.Yes R w (2*K.pre)) (g' : G.Yes R w' (2*K.pre))
    (lo : a≤F.lo) (aligned : F.lo=G.lo) (room : F.lo+2*g.d≤b) :
    F.f=G.f ∧ F.q=G.q := by
  have := f.small
  have := g'.small
  have := K.wide
  have := g.positive
  have := f.extent (by omega)
  have := g'.extent (by omega)
  have e : F.f=G.f := by
    apply fine_wilf (l:=(F.lo:Int)) (r:=(F.lo:Int)+2*g.d) f.support.primitive.1
      g'.support.primitive.1 f.support.primitive.2.1 g'.support.primitive.2.1 (by omega)
    intro i left right
    rw [←f.support.letters _ left (by omega),u.agree _ (by omega) (by omega),
      g'.support.letters _ (by omega) (by omega)]
  exact ⟨e,by have := Least.unique (a:=f.support.primitive) (b:=g'.support.primitive) e;omega⟩

end Fragment
end
end GSH.Mixed.Geom
