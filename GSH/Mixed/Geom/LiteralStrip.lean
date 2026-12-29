module

public import GSH.Mixed.Geom.NearStrip

@[expose] public section

/-!
If no deleting raw support starts before the inspected endpoint,
the receiving strip is the exact raw prefix, unmarked in the tape
before rule 2. The proof includes incomplete frames. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {l : List (Run α)} {a b n : Nat} {y : Run α → Prior → D}

theorem Run.Ready.long_writing (h : F.Ready K w p) (clear : (F.plan K w p).del K=0)
    (T : Action α M V) (x : D) :
    K.pre≤(F.frame K w p T x).writing.length := by
  have := h.same_edge clear
  have := h.run.span
  have := h.port_trims
  have := K.wide
  rw [←h.retained_part,part_length w h.within]
  omega

theorem Run.Ready.straight_gap (h : F.Ready K w p) (clear : (F.plan K w p).del K=0)
    (T : Action α M V) (y : Run α → Prior → D) :
    Tape.lastGap T (K.step w T y p F)=none := by
  have := h.long_writing clear T (y F p)
  have := K.wide
  have := g.positive
  have off : (F.plan K w p).stamp K=false := by simp [Plan.stamp,clear]
  apply Tape.frame_ending _ (by omega)
  simp [Run.frame,Run.terminal,off]

def Unchanged (R : Raw α g) (l : List (Run α)) (n : Nat) : Prop :=
  ∀ F∈l, F.start R < n → F.count R<g.period

def clearWord (M : Type) (w : Word α) := w.map (fun a => (a,(none : Option M)))

theorem clearWord_part (M : Type) {u v : Word (Decorated α M)} {z : Nat}
    (e : u=clearWord M (part w a b)++v)
    (early : a≤z) (late : z≤b) : ∃ v, u=clearWord M (part w a z)++v := by
  rw [e,←part_append w early late,clearWord,List.map_append,List.append_assoc]
  exact ⟨_,rfl⟩

namespace Unchanged
variable (safe : Unchanged R l n) (valid : K.Valid w p l)
    (bound : n≤w.length)
include safe valid bound

theorem plain (T : Action α M V) (y : Run α → Prior → D) (early : p.out≤n) :
    ∃ r, Tape.decorated T (K.interval w T y p l w.length) =
      clearWord M (part w p.out n)++r := by
  induction l generalizing p with
  | nil =>
    rw [Control.interval,Control.stream,List.nil_append,Tape.decorated_plain]
    exact clearWord_part M (v:=[]) (by rw [List.append_nil];rfl) early bound
  | cons F l ih =>
    rw [Control.interval_cons]
    by_cases soon : n≤F.input R p
    · rw [Control.step,List.append_assoc,Tape.decorated_append,Tape.decorated_plain]
      exact clearWord_part M rfl early soon
    have small := safe _ (by simp) (Nat.lt_of_le_of_lt (F.pos_start R _)
      (show F.input R p<n by omega))
    have clear : (F.plan K w p).del K=0 := Plan.del_lt small
    rw [Tape.decorated_append,valid.ready.step_plain clear,valid.ready.straight_gap clear]
    by_cases within : n≤F.output K w p
    · exact clearWord_part M rfl early within
    obtain ⟨r,z⟩ := ih (fun _ h => safe _ (List.mem_cons_of_mem _ h))
      valid.rest (show F.output K w p≤n by omega)
    change Tape.decorated T _ = clearWord M (part w (F.output K w p) n)++r at z
    have lo : p.out≤F.output K w p := by have := valid.ready.early;omega
    change ∃ r, _ ++ Tape.decorated T (K.interval w T y (F.after K w p) l w.length) = _ ++ r
    rw [z,←part_append w lo (show F.output K w p≤n by omega)]
    simp only [clearWord,List.map_append,List.append_assoc]
    exact ⟨r,rfl⟩

theorem letters (T : Action α M V) (y : Run α → Prior → D) (early : p.out≤n) :
    ∃ r, Tape.letters (K.interval w T y p l w.length) = part w p.out n ++ r := by
  obtain ⟨r,eq⟩ := safe.plain valid bound T y early
  rw [←Tape.decorated_letters T,eq,List.map_append,clearWord,List.map_map]
  refine ⟨r.map Prod.fst,?_⟩
  change List.map id (part w p.out n) ++ _= _
  simp

end Unchanged
end
end GSH.Mixed.Geom
