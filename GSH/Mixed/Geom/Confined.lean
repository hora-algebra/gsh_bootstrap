module

public import GSH.Mixed.Geom.NoSupplement

@[expose] public section

/-! The high-high confinement theorem (12.6) for the actual
projected tape, including every explicit and derived mark in
the protected interior on both sides. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l r : List (Run α)} {y : Run α → Prior → D}
  {U : Panel K w T t} {a b n n₂ c : Nat}
  {B : Group α} {q : List (Group α)} {P : Pins K}

namespace HighMeeting

theorem direct_clear (h : HighMeeting K w n a a n₂)
    (act : U.Actual y) (before : K.coord w a+n<x+a) (after : x<K.coord w n₂) :
    ¬U.Explicit x := by
  obtain ⟨l,r,pos,prior,safe⟩ := h.direct_safe
  have mem := (K.mem_runs w).mpr U.ok.run
  rw [pos] at mem
  rcases List.mem_append.mp mem with early|late
  · intro mark
    have := mark.range
    have := act.date_le pos early
    have := act.coords
    have := K.coord_mono w (show U.date≤n by omega)
    have := h.direct_straight.fix a h.placed (by have := h.long;omega)
    omega
  exact act.no_explicit_right safe late after

theorem explicit_bound (h : HighMeeting K w n a b n₂)
    (left : PriorShape P w a) (right : RightTest P w b)
    (act : U.Actual y) (before : K.coord w b+n<x+a) (after : x<K.coord w n₂)
    (mark : U.Explicit x) :
    x≤K.coord w b ∧ K.coord w b≤x+seamMargin K := by
  have := h.long
  have := h.live
  rcases high_join h.phase (by omega) h.ordered h.pads h.left h.right with e|⟨l,r,B,q,z⟩
  · subst b
    exact (h.direct_clear act before after mark).elim
  obtain ⟨dl,ml,west,short,bounded⟩ := h.coverL
  obtain ⟨dr,mr,east,short₂,bounded₂⟩ := h.coverR
  have eq := z.seam (z.protect east short₂ (by omega) (Nat.le_refl _))
  have prior := z.protect_left west short bounded h.placed
  have later := z.protect east short₂ bounded₂ (by omega)
  have mem := (K.mem_runs w).mpr U.ok.run
  have split := z.order
  rw [List.append_assoc] at split
  rw [split] at mem
  rcases List.mem_append.mp mem with early|upper
  · unfold Join.contact at eq
    exact (act.no_explicit_left split prior early (by omega) mark).elim
  rcases List.mem_append.mp upper with inside|late
  · have close := z.list.good.near z.chain.small
      (P:=P) (by rw [z.first];exact left) split
    have tail : Group.Tail P w (Group.terminal B q) := Or.inl (by
      rw [Group.terminal_last,z.last];exact right)
    obtain ⟨Q,_,e,trace⟩ := z.chain.track z.enter close tail z.order act inside
    have := trace.marked e mark
    rw [z.first,←eq] at this
    omega
  exact (act.no_explicit_right later late after mark).elim

theorem confines (h : HighMeeting K w n a b n₂)
    (left : PriorShape P w a) (right : RightTest P w b)
    (text : t=K.project w T y)
    (before : K.coord w b+n<x+a) (after : x+4*g.d≤K.coord w n₂)
    (mark : (observed T R t x).2≠none) :
    x≤K.coord w b ∧ K.coord w b≤x+seamMargin K := by
  have := g.positive
  have := K.coord_mono w h.live
  have := Control.coord_last text
  obtain ⟨B,act,e|⟨rfl,active,extra⟩⟩ := Panel.marks text (by omega) mark
  · exact h.explicit_bound left right act before (by omega) e
  exact (h.no_bridge text act active before after extra).elim

theorem unchanged (h : HighMeeting K w n a b n₂)
    (left : PriorShape P w a) (right : RightTest P w b)
    (text : t=K.project w T y)
    (before : K.coord w b+n<x+a) (after : x+4*g.d≤K.coord w n₂)
    (far : x+seamMargin K<K.coord w b ∨ K.coord w b<x) :
    observed T R t x=(line R.letter (letters t) x,none) := by
  apply Prod.ext (signal_label _ _ _ _)
  apply Classical.byContradiction
  intro mark
  have := h.confines left right text before after mark
  omega

end HighMeeting
end
end GSH.Mixed.Geom
