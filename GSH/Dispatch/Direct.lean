module

public import GSH.Dispatch.Station

@[expose] public section

/-!
The four direct uses of a high order. The conclusion in all
cases accounts for the stamp even if an observation or a seal
was obtained by reading only underlying letters.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V H : Type} {T : Avoider.Action A M V} {p : Param}
  {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
open Pulse High Scan Pinning PowerTrials
variable {E : Type} {K : Service T p} {P : Config E K.n K.τ}
  {a z x y r ρ δ m : Int} {f h : High.Line A}
namespace Station
variable (S : Station K P) (c : Calls p M V H K.n)
  {i : In p V} {o : Out p M V} {t t' : S.tag} {point : Option H}

def fires (f : High.Line A) (z : Int) (q : Query M K.n) :=
  q.fire (tape (block T f) (High.track S.G.Z f z) K.n)
    (flags S.F.toFrame z (High.track S.G.Z f z))

def quiet (f : High.Line A) (z : Int) (q : Pulse.Extra (Call p M V) V H M K.n) :=
  ∀ x a, q=some (x,a) → ¬S.fires f z x

theorem mark (e : c.mark=some (request i o,point)) (w : M) :
    payment (T:=T) (pair i o) point w (S.issued c f z r w) :=
  S.sent c ((S.screen c z).mark e) w

variable {q : Query M K.n}

theorem inform (a : c.mark=none)
    (e : c.informed=some (q,request i o,none)) (hit : S.fires f z q) (w : M) :
    payment (T:=T) (pair i o) none w (S.issued c f z r w) :=
  S.sent c ((S.screen c z).inform a e hit) w

theorem terminal (a : c.mark=none)
    (b : S.quiet f z c.informed)
    (e : c.terminal=some (q,request i o,point)) (hit : S.fires f z q) (w : M) :
    payment (T:=T) (pair i o) point w (S.issued c f z r w) :=
  S.sent c ((S.screen c z).at_end a b e hit) w

structure Pass (f : High.Line A) (z : Int) : Prop where
  clean : c.mark=none
  low : S.quiet f z c.informed
  stop : S.quiet f z c.terminal

abbrev west (t : S.tag) := first (S.read t)
abbrev east (t : S.tag) := last (S.read t)

theorem ordinary (ok : S.Pass c f z)
    (ne : t≠t') (l : S.G.left t x (cut f 0 x))
    (u : S.G.right t' h y) (same : Mix.Period.Same 0 (30*S.F.N) (shift f x) h)
    (d : Physical.Near S.F.N S.F.D x y z) (w : M) :
    payment (T:=T) (pair (S.west t) (S.east t')) none w (S.issued c f z r w) := by
  apply S.sent c _ w
  exact S.G.crosses (S.screen c z) ne l u same d S.combine rfl ok.clean (by
    intro e h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ok.low
    · exact ok.stop)

variable {j : P.J}

theorem extra (ok : S.Pass c f z)
    (ne : t≠t') (l : West (S.X.atKey j) S.B t x δ m (cut f 0 δ))
    (u : S.F.R t' y)
    (d : Physical.Near S.F.N S.F.D x y z) (w : M) :
    payment (T:=T) (pair (S.west t) (S.east t')) none w (S.issued c f z r w) := by
  apply S.sent c _ w
  unfold Core.triggered
  exact ((S.screen c z).masked ok.clean ok.low ok.stop).trans
    (West.cross S.combine ne l u d)

end Station
end
end GSH.Dispatch
