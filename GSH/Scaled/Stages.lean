module

public import GSH.Scaled.Geometry

@[expose] public section

/-!
Construction order differs from digit order. The inner stage
comes first to release its concrete tag count. Its digits are
after all ordinary levels. The other two extra stages are last
in both orders.
-/
set_option autoImplicit false
namespace GSH.Scaled
open Physical High
variable {n : Nat}

abbrev Index (n : Nat) := Fin (n+4)

def inner (n : Nat) : Index n := ⟨0,by omega⟩
def early (n : Nat) : Index n := ⟨1,by omega⟩
def late (h : Fin n) : Index n := ⟨h.val+2,by omega⟩
def outer (n : Nat) : Index n := ⟨n+2,by omega⟩
def positive (n : Nat) : Index n := ⟨n+3,by omega⟩

def stage : Role n → Index n
| .inner => inner n
| .outer => outer n
| .positive => positive n
| .ordinary f => if f.late then late f.h else early n

def role (i : Index n) (h : Fin n) : Role n :=
  if _u : i.val=0 then .inner else if _v : i.val=1 then .ordinary ⟨h,false⟩ else
  if _p : i.val=n+2 then .outer else if _q : i.val=n+3 then .positive else
  .ordinary ⟨⟨i.val-2,by omega⟩,true⟩

theorem resolved (r : Role n) (h : Fin n) (a : ∀ j, r=.ordinary j → h=j.h) :
    role (stage r) h=r := by
  cases r with
  | inner => rfl
  | outer => simp [stage,role,outer]
  | positive => simp [stage,role,positive]
  | ordinary f =>
    subst_vars
    rw [a f rfl]
    rcases f with ⟨f,b⟩
    cases b
    · rfl
    · simp [stage,late,role,show f.val≠n by omega,show f.val≠n+1 by omega]

theorem recover (i : Index n) (h : Fin n) : stage (role i h)=i := by
  apply Fin.ext
  unfold role
  repeat' split
  all_goals simp [stage,inner,outer,positive,late,early] <;> omega

def index (i : Index n) :=
  if i.val=0 then n+1 else if i.val≤n+1 then i.val-1 else i.val

def position (n j : Nat) :=
  if j=n+1 then 0 else if j≤n then j+1 else j

theorem back (i : Index n) : position n (index i)=i.val := by
  unfold position index
  repeat' split
  all_goals omega

theorem injective {i j : Index n} (eq : index i=index j) : i=j := by
  apply Fin.ext
  rw [←back i,←back j,eq]

theorem last (i : Index n) : index i≤n+3 := by
  unfold index
  repeat' split
  all_goals omega

theorem extras (i : Index n) (h : Fin n)
    (other : ∀ j, role i h≠.ordinary j) : n<index i := by
  rw [←recover i h]
  cases z : role i h with
  | ordinary f => exact False.elim (other f z)
  | _ => simp [stage,index,inner,outer,positive]

theorem ordinary (f : Family n) :
    index (stage (.ordinary f))=if f.late then f.h.val+1 else 0 := by
  rcases f with ⟨h,b⟩
  cases b
  · simp [stage,early,index]
  · simp [stage,late,index,show h.val+2≤n+1 by omega]

theorem early_at {i : Index n} {h : Fin n} {f : Family n}
    (e : role i h=.ordinary f) (b : f.late=false) : index i=0 ∧ h=f.h := by
  have eq := recover i h
  rw [e,stage,b] at eq
  have a : early n=i := eq
  subst i
  have hh : Role.ordinary ⟨h,false⟩=Role.ordinary f := e
  cases hh
  exact ⟨by simp [index,early],rfl⟩

theorem ordinary_bound {i : Index n} {h : Fin n} {f : Family n}
    (e : role i h=.ordinary f) : index i≤f.h.val+1 := by
  rw [←recover i h,e,ordinary]
  split <;> omega

theorem late_at {i : Index n} {h : Fin n} {f : Family n}
    (e : role i h=.ordinary f) (b : f.late=true) : index i=f.h.val+1 := by
  rw [←recover i h,e,ordinary,b,ite_eq_left rfl]

end GSH.Scaled

