module

public import GSH.Dispatch.Direct

@[expose] public section

/-!
Replay predicate for the right side. The first argument of
a continuation test is the actual product from the issuing
origin to the next default visit. No bound on the number of
possible readings is assumed for correctness.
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

abbrev Test (p : Param) (M V H : Type) :=
  M → Steady p M V H → Prop

def valid (t : S.tag) (test : Test p M V H) (u : Reading p V H M K.n) :=
  verifies K u (S.west t) (S.east t) test

def accepts (R : Rule (Call p M V) V H M K.n) (t : S.tag)
    (h : High.Line A) (y r : Int) (test : Test p M V H) :=
  ∀ u, S.G.answers R t h y r u → S.valid t test u

def resume (R : Rule (Call p M V) V H M K.n) (t : S.tag) (g : M) :=
  (S.X.details (S.F.info t).2).result T K.B R g

variable {test : Test p M V H}

def alternative (t : S.tag) (test : Test p M V H) (w : M) (u : Steady p M V H) :=
  payment (T:=T) (S.read t) none w u ∨ test w u

theorem actual (e : (S.F.lev K.n).M≤r)
    (ok : S.valid t test (S.result c f z r)) :
    S.alternative t test (block T f 0 r) (S.issued c f z r (block T f 0 r)) := by
  rcases ok with pay|next
  · left
    exact direct K _ pay _
  · right
    have hit : (S.result c f z r).product T=block T f 0 r := S.G.out_product _ e
    rw [hit] at next
    exact next

theorem local_actual (l : S.G.left t x (cut f 0 x))
    (same : Mix.Period.Same 0 (30*S.F.N) (shift f x) h)
    (sum : x+y=z) (e : (S.F.lev K.n).M≤x+r)
    (ok : S.accepts (S.screen c z).rule t h y r test) :
    S.alternative t test (block T f 0 (x+r))
      (S.issued c f z (x+r) (block T f 0 (x+r))) :=
  S.actual c e (ok _ (S.G.truthful _ l same sum))

theorem far_actual {j : P.J} (l : West (S.X.atKey j) S.B t x δ m (cut f 0 δ))
    (u : East (S.X.atKey j) S.B t y m h) (sum : x+y=z) (le : δ≤r)
    (ok : S.valid t test (S.resume (S.screen c z).rule t (block T f δ r))) :
    S.alternative t test (block T f 0 r) (S.issued c f z r (block T f 0 r)) := by
  have hit : S.resume (S.screen c z).rule t (block T f δ r)=S.result c f z r :=
    West.replay _ l u sum le
  rw [hit] at ok
  exact S.actual c (Int.le_trans l.2.2.2.1 le) ok

def honest (f : High.Line A) (z r : Int) (test : Test p M V H) :=
  test (block T f 0 r) (S.issued c f z r (block T f 0 r))

theorem valid_of_honest (e : (S.F.lev K.n).M≤r) (yes : S.honest c f z r test)
    {u : Reading p V H M K.n}
    (other : Compatible T (request (S.west t) (S.east t)) (S.result c f z r) u) :
    S.valid t test u := by
  apply Dispatch.offered K _ _ _ _ _ u other
  have hit : (S.result c f z r).product T=block T f 0 r := S.G.out_product _ e
  rw [hit]
  exact yes

end Station
end
end GSH.Dispatch
