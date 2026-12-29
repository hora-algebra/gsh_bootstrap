module

public import GSH.Pulse.Observe

@[expose] public section

/-!
Actual local instructions on a high visit. The prescribed instruction
may depend on the word and on a bounded list of prior selectors.
Spurious trials must realize the requested ordinary instruction without
any prescription in this list. The comparison with the true trial is
made before choosing a final letter, except for the last known product.
-/
set_option autoImplicit false
namespace GSH.Pulse
open GSH.High GSH.Scan GSH.Avoider
open scoped Classical
noncomputable section

structure Offer (C V : Type) where
  cmd : C
  x : V
  y : V

/-- The additional field is present for an exceptional starting site. -/
abbrev Directed (C V H : Type) := Offer C V × Option H
abbrev Rule (C V H M : Type) (n : Nat) :=
  High.Vector M n → Flags n → Option (Directed C V H)

structure Table {A M V : Type} (T : Action A M V) (C : Type) (n : Nat) where
  correct : V → V → V
  cancels : ∀ x y, T.plus x (correct x y)=y
  label : High.Vector M n → C
  beta : High.Vector M n → Letters M → V

structure Local (C V H M : Type) (n : Nat) where
  cmd : C
  start : Option H
  data : High.Vector M n
  b : Letters M → V

variable {A M V C H : Type} {n k i j a m : Nat} {τ t x y o u r : Int}
  {F : High.Frame n τ k} {Z : Markers A F} {f h : Line A} {w p : Path}
  {T : Action A M V} {v : High.Vector M n} {z : Flags n}

def issue (B : Table T C n) (R : Rule C V H M n) (v : High.Vector M n) (z : Flags n) :
    Local C V H M n :=
  match R v z with
  | none => ⟨B.label v,none,v,B.beta v⟩
  | some (c,h) => ⟨c.cmd,h,v,High.cancel T B.correct n c.x c.y v⟩

theorem issue_data (B : Table T C n) (R : Rule C V H M n)
    (v : High.Vector M n) (z : Flags n) : (issue B R v z).data=v := by
  unfold issue
  split <;> rfl

def Sends (T : Action A M V) (c : Offer C V) (h : Option H) (d : Local C V H M n) :=
  d.cmd = c.cmd ∧ d.start=h ∧ ∀ z, T.plus (T.act c.x (stamp T d.data z)) (d.b z)=c.y

theorem issue_direct (B : Table T C n) (R : Rule C V H M n) (c : Offer C V) (h : Option H)
    (a : R v z=some (c,h)) : Sends T c h (issue B R v z) := by
  rw [issue,a]
  exact ⟨rfl,rfl,fun _ => B.cancels _ _⟩

theorem issue_default (B : Table T C n) (R : Rule C V H M n) (c : Offer C V)
    (a : R v z=none) (e : B.label v=c.cmd)
    (d : ∀ g, B.beta v g=High.cancel T B.correct n c.x c.y v g) :
    Sends T c none (issue B R v z) := by
  rw [issue,a]
  exact ⟨e,rfl,fun g => by dsimp;rw [d]; exact B.cancels _ _⟩

abbrev Exceptions (M : Type) (n : Nat) := List (Trial.Exception (Letters M) n)

def Controlled (R : Rule C V H M n) (r : Nat) :=
  ∃ l : Exceptions M n, l.length≤r ∧ ∀ (v : High.Vector M n) (z : Flags n) (j : Nat),
    Starts z j → j≤n → R v z ≠ none → ∃ e ∈ l, e.hits j v

namespace Controlled

theorem empty : Controlled (C:=C) (V:=V) (H:=H) (M:=M) (n:=n) (fun _ _ => none) 0 :=
  ⟨[],Nat.le_refl _,fun _ _ _ _ _ h => (h rfl).elim⟩

theorem mono {R : Rule C V H M n} (s : Controlled R i) (p : i≤j) : Controlled R j := by
  obtain ⟨l,a,h⟩ := s
  exact ⟨l,Nat.le_trans a p,h⟩

theorem refine {R R' : Rule C V H M n} (s : Controlled R i)
    (sub : ∀ v z, R v z=none → R' v z=none) : Controlled R' i := by
  obtain ⟨l,a,h⟩ := s
  exact ⟨l,a,fun v z j t le p => h v z j t le fun g => p (sub v z g)⟩

theorem byQuery {R : Rule C V H M n} (q : Query M n)
    (only : ∀ v z, R v z≠none → q.fire v z) : Controlled R 1 :=
  ⟨[q.exception],Nat.le_refl _,fun v z _ s le h =>
    ⟨q.exception,List.mem_singleton_self _,q.paid (only v z h) s le⟩⟩

theorem byCenters {R : Rule C V H M n} {X : High.Vector M n → Prop}
    (s : Small m X) (only : ∀ v z, R v z≠none → X v) : Controlled R m := by
  obtain ⟨xs,bd,ok⟩ := s
  refine ⟨xs.map Trial.Exception.singleton,by simpa using bd,?_⟩
  intro v z j _ le used
  exact ⟨_,List.mem_map.mpr ⟨v,ok v (only v z used),rfl⟩,Trial.Exception.single_hit v le⟩

theorem combine {R R₁ R₂ : Rule C V H M n} (a : Controlled R₁ i) (b : Controlled R₂ j)
    (sub : ∀ v z, R₁ v z=none → R₂ v z=none → R v z=none) : Controlled R (i+j) := by
  obtain ⟨l,m,g⟩ := a
  obtain ⟨r,u,h⟩ := b
  refine ⟨l++r,by rw [List.length_append];omega,?_⟩
  intro v z k t le used
  by_cases e : R₁ v z=none
  · obtain ⟨w,a,b⟩ := h v z k t le (fun eq => used (sub v z e eq))
    exact ⟨w,List.mem_append.mpr (.inr a),b⟩
  obtain ⟨w,a,b⟩ := g v z k t le e
  exact ⟨w,List.mem_append.mpr (.inl a),b⟩

end Controlled

def prior (R S : Rule C V H M n) : Rule C V H M n :=
  fun v z => (R v z).or (S v z)

theorem prior_bounded {R S : Rule C V H M n} (a : Controlled R i) (b : Controlled S j) :
    Controlled (prior R S) (i+j) := a.combine b fun _ _ e g => by rw [prior,e,g];rfl

def ask (q : Query M n) (d : Directed C V H) : Rule C V H M n :=
  fun v z => if q.fire v z then some d else none

theorem ask_bounded (q : Query M n) (d : Directed C V H) :
    Controlled (ask q d) 1 := Controlled.byQuery q (by
      intro v z h
      by_cases e : q.fire v z
      · exact e
      · exact (h (ite_eq_right e)).elim)

end
end GSH.Pulse
