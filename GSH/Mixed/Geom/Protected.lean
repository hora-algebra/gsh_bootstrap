module

public import GSH.Mixed.Geom.LiteralStrip

@[expose] public section

/-!
The high-high chain spelling inside the actual full projection.
Guarding the receiving strip suffices for the offset calculation
even when the last physical group extends far into the right arm.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {a b n d m : Nat} {B : Group α} {q : List (Group α)}
  {l r : List (Run α)} {y : Run α → Prior → D}

namespace Group
theorem end_element (B : Group α) (l : List (Group α)) :
    (terminal B l).run ∈ runs B l := by
  induction l generalizing B with
  | nil => exact List.mem_cons_self
  | cons X l ih => exact List.mem_cons_of_mem _ (ih X)

theorem end_bound (valid : K.Valid w p (runs B q)) :
    (K.next w p (runs B q)).out≤(terminal B q).run.stop R := by
  induction q generalizing p B with
  | nil => exact valid.ready.early.2.2.2
  | cons Q q ih => exact ih valid.rest

end Group

namespace HighJoin
variable (h : HighJoin K w l r B q a b)
include h

theorem rest : K.Valid w (K.next w .first (l++Group.runs B q)) r := by
  have valid := K.run_valid w
  rw [h.order] at valid
  exact valid.split.2

theorem beyond (mem : F∈r) : b<F.start R+2*g.d := by
  have order := K.runs_sorted w
  have inside : F∈K.runs w := by rw [h.order];exact List.mem_append_right _ mem
  rw [h.order] at order
  have earlier := (List.pairwise_append.mp order).2.2 _ (List.mem_append_right _
    (Group.end_element B q)) _ mem
  have := K.wide
  have := g.positive
  have := h.list.end_good.1.1.ordered_aligned ((K.mem_runs w).mp inside) (by omega)
    (by omega) earlier
  have := h.list.end_good.1.last_aligned.bounds.2
  have := Group.terminal_last R B q
  have := h.last
  omega

theorem prior :
    (K.next w .first (l++Group.runs B q)).out ≤ b + 1502*g.base*g.d := by
  rw [Control.next_append]
  have le := Group.end_bound (h.chain.valid h.step)
  have pos := h.list.end_good
  have endAt := (Group.terminal_last R B q).trans h.last
  have age := h.right.age pos.1 endAt pos.2
  have := pos.1.right_length
  have := Nat.mul_le_mul (Nat.le_of_lt age) pos.1.1.small
  omega

theorem protect (bare : Bare R w b d m) (short : m+2*g.d≤g.period)
    (bounded : n+g.d+m*g.d≤d) (inward : b≤n) :
    Unchanged R r n := by
  intro F mem early
  have inside : F∈K.runs w := by rw [h.order];exact List.mem_append_right _ mem
  have := K.wide
  have := g.positive
  exact Nat.lt_of_lt_of_le (bare.near_start ((K.mem_runs w).mp inside) (by omega)
    (Nat.le_of_lt (h.beyond mem)) (by omega)) short

theorem projected (bare : Bare R w b d m) (short : m+2*g.d≤g.period)
    (bounded : n+g.d+m*g.d≤d) (inward : b+1502*g.base*g.d≤n) (live : n≤w.length)
    (T : Action α M V) (y : Run α → Prior → D) :
    ∃ v, Tape.letters (K.project w T y) =
      Tape.letters (K.interval w T y .first l a) ++ part w b n ++ v := by
  have later := Nat.le_trans h.prior inward
  have guard := h.protect bare short bounded (by omega)
  obtain ⟨v,tail⟩ := guard.letters h.rest live T y later
  refine ⟨v,?_⟩
  rw [←h.letters T y (by omega) later,Control.project,h.order,
    Control.interval_append,Tape.letters_append,tail,Control.interval,
    Tape.letters_append,Tape.letters_plain,List.append_assoc]

theorem right_suffix (bare : Bare R w b d m) (short : m+2*g.d≤g.period)
    (bounded : n+g.d+m*g.d≤d) (inward : b+1502*g.base*g.d≤n) (live : n≤w.length)
    (T : Action α M V) (y : Run α → Prior → D) :
    let i := (Join.contact K w l a).toNat
    part (Tape.letters (K.project w T y)) i (i+(n-b))=part w b n := by
  obtain ⟨v,e⟩ := h.projected bare short bounded inward live T y
  dsimp only
  rw [←h.contact T y,Int.toNat_natCast,Tape.headAt,e,part,List.append_assoc,
    List.drop_left,Nat.add_sub_cancel_left,←part_length w live,List.take_left]

end HighJoin
end
end GSH.Mixed.Geom
