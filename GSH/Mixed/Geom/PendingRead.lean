module

public import GSH.Mixed.Geom.PendingPanel

@[expose] public section

/-! Before the onset of possible uncertain stamp positions,
the actual unresolved suffix and a literal replacement have
the same spelling and no visible internal marks. -/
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

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

namespace PendingPanel
variable (h : PendingPanel P U y n a c)
include h

theorem unmarked (guard : n+2*g.base*g.d≤a)
    (lo : U.start≤i) (hi : i+seamMargin K<c) :
    i<headAt t ∧ ¬Touches t i := by
  have := h.room guard
  have := h.left
  exact (base_clear T R.letter t i).mp
    (signal_unmarked (h.departure.clear i (by omega) hi)).2

theorem same (guard : n+2*g.base*g.d≤a)
    (lo : U.start≤i) (hi : i<c) :
    line R.letter (letters t) i=
      line R.letter (letters (U.left++plain (part w U.first a) : Tape α M D g.d)) i := by
  have := h.room guard
  have := h.left
  have := h.past
  have := h.departure.balance.live
  rw [letters_append,letters_plain]
  have e : line R.letter (letters U.left ++ part w U.first a) i=
      line R.letter (part w U.first a) ((i-U.start:Nat):Int) := by
    unfold line
    rw [Int.toNat_natCast,Int.toNat_natCast,List.getElem?_append_right lo]
    rfl
  rw [e,line_part _ _ _ _ _ (by omega) (by omega),
    h.departure.letters (U.first+(i-U.start)) i (by omega) (by omega) (by omega)]
  congr 1

theorem calm (guard : n+2*g.base*g.d≤a) (far : x+seamMargin K≤c) :
    Calm g.d U.start x (U.frame.emit++U.rest) := by
  have act : t=U.left++(U.frame.emit++U.rest) :=
    U.text.trans (List.append_assoc ..)
  constructor
  · apply Classical.byContradiction
    intro large
    have lt := (h.unmarked guard
      (i:=U.start+headAt (U.frame.emit++U.rest)) (by omega) (by omega)).1
    rw [congrArg headAt act] at lt
    simp only [Panel.start,headAt,letters_append,List.length_append] at lt
    exact Nat.not_lt.mpr (Nat.le_refl _) lt
  · intro i hi touch
    apply (h.unmarked guard (i:=U.start+i) (by omega) (by omega)).2
    exact (congrArg (fun u => Touches u (U.start+i)) act).mpr (touch.right _)
  intro b k j z v fin
  have := h.late
  have start : U.stop=U.start+U.frame.writing.length := rfl
  rcases fin.split with ⟨_,f,_⟩|f
  · have := f.emit
    exact ⟨by omega,fun use => by have := h.active (by rw [←f.emit.2.1];exact use);omega⟩
  obtain ⟨_,here⟩ := h.first
  have form : WellFormed (80*g.base) U.rest := by
    rw [here.following]
    exact here.rest.interval_syntax _ _
  rw [Frame.width_emit] at f
  have := f.bounds
  refine ⟨by omega,fun use => ?_⟩
  have := f.active_after form use
  have := K.scales
  omega

theorem smooth (guard : n+2*g.base*g.d≤a) (far : x+seamMargin K≤c) :
    Smooth R.letter t (K.westTape w a T y) x := by
  have := h.past
  have := h.left
  rw [h.eq]
  refine ⟨U.left,U.frame.emit++U.rest,plain (part w U.first a),
    U.text.trans (List.append_assoc ..),rfl,h.calm guard far,.plain _ ?_,?_⟩
  · rw [part_length _ h.departure.balance.live]
    change x≤U.start+_
    omega
  intro i lo hi
  exact h.same guard lo (by omega)

end PendingPanel
end
end GSH.Mixed.Geom
