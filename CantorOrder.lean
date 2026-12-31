import Std

/-!
Ordered observations on clopen partitions. Each movable pair is disjoint
from every other pair. The prefix is an arbitrary list of colours already
present; only a genuinely new colour is appended. Outputs need only a
subtraction for which x - x = 0. This covers any characteristic.
-/

namespace Logic.CantorOrder

inductive Word (α : Type) where
  | empty
  | fixed (x : α) (rest : Word α)
  | exchange (x y : α) (rest : Word α)

namespace Word
variable {α β : Type}

def letters : Word α → List α
  | .empty => []
  | .fixed x t => x :: t.letters
  | .exchange x y t => x :: y :: t.letters

def pairs : Word α → Nat
  | .empty => 0
  | .fixed _ t => t.pairs
  | .exchange _ _ t => t.pairs + 1

variable [DecidableEq α]

def put (u : List α) (x : α) := if x ∈ u then u else u ++ [x]

theorem oldPut (u : List α) (x z : α) (h : z ∈ u) : z ∈ put u x := by
  unfold put
  split
  · exact h
  · exact List.mem_append.mpr (Or.inl h)

theorem herePut (u : List α) (x : α) : x ∈ put u x := by
  unfold put
  split
  · assumption
  · simp

theorem both (u : List α) (x y z : α) (h : z ∈ u ∨ z = x ∨ z = y) :
    z ∈ put (put u x) y := by
  rcases h with h | h | h
  · exact oldPut _ _ _ (oldPut _ _ _ h)
  · subst z
    exact oldPut _ _ _ (herePut _ _)
  · subst z
    exact herePut _ _

def diff [Sub β] (f : List α → β) : Word α → List α → β
  | .empty, u => f u
  | .fixed x t, u => t.diff f (put u x)
  | .exchange x y t, u => t.diff f (put (put u x) y) - t.diff f (put (put u y) x)

omit [DecidableEq α] in
theorem lengthPos (x : α) (v : List α) (h : x ∈ v) : 0 < v.length := by
  cases v with
  | nil => simp at h
  | cons => simp

theorem cost [Zero β] [Sub β] (cancel : ∀ b : β, b - b = 0)
    (f : List α → β) (t : Word α) (u v : List α)
    (cover : ∀ z ∈ t.letters, z ∈ u ∨ z ∈ v)
    (live : t.diff f u ≠ 0) : 2*t.pairs ≤ v.length := by
  induction t generalizing u v with
  | empty => simp [pairs]
  | fixed x t ih =>
    apply ih (put u x) v _ live
    intro z hz
    exact (cover z (List.mem_cons.mpr (Or.inr hz))).imp (oldPut _ _ _) id
  | exchange x y t ih =>
    rw [diff] at live
    have distinct : x ≠ y := by
      intro eq
      subst y
      exact live (cancel _)
    have newX : x ∉ u := by
      intro h
      have h' := oldPut u y x h
      have l : put u x = u := if_pos h
      have r : put (put u y) x = put u y := if_pos h'
      rw [l, r] at live
      exact live (cancel _)
    have newY : y ∉ u := by
      intro h
      have h' := oldPut u x y h
      have l : put u y = u := if_pos h
      have r : put (put u x) y = put u x := if_pos h'
      rw [l, r] at live
      exact live (cancel _)
    have xv : x ∈ v := (cover x (by simp [letters])).resolve_left newX
    have yv : y ∈ v := (cover y (by simp [letters])).resolve_left newY
    have yy := (List.mem_erase_of_ne (Ne.symm distinct)).mpr yv
    let w := (v.erase x).erase y
    have count : w.length + 2 = v.length := by
      have pos := lengthPos y (v.erase x) yy
      unfold w
      rw [List.length_erase_of_mem yy]
      have r := List.length_erase_of_mem xv
      omega
    have rest : ∀ z ∈ t.letters, (z ∈ u ∨ z = x ∨ z = y) ∨ z ∈ w := by
      intro z hz
      rcases cover z (by simp [letters, hz]) with s | s
      · exact Or.inl (Or.inl s)
      by_cases e : z = x
      · exact Or.inl (Or.inr (Or.inl e))
      by_cases d : z = y
      · exact Or.inl (Or.inr (Or.inr d))
      exact Or.inr ((List.mem_erase_of_ne d).mpr ((List.mem_erase_of_ne e).mpr s))
    have bound : 2*t.pairs ≤ w.length := by
      by_cases first : t.diff f (put (put u x) y) = 0
      · apply ih (put (put u y) x) w
        · intro z hz
          exact (rest z hz).imp (fun h => both u y x z (h.imp_right Or.symm)) id
        · intro second
          rw [first, second] at live
          exact live (cancel _)
      · apply ih (put (put u x) y) w _ first
        intro z hz
        exact (rest z hz).imp (both u x y z) id
    rw [pairs]
    omega

#print axioms cost
end Word

section Signed
variable {α β : Type} [Add β] [Sub β]

/-- Inclusion and exclusion over all nonempty subsets, splitting off the
    singleton first coordinate and the two choices over each later subset. -/
def distribute (f : α → β) (zero : β) : List (α → α) → α → β
  | [], _ => zero
  | a :: xs, u => f (a u) + (distribute f zero xs u - distribute f zero xs (a u))

theorem present (f : α → β) (zero : β)
    (cancel : ∀ x y : β, x + (y - y) = x)
    (recover : ∀ x y : β, x + (y - x) = y)
    (xs : List (α → α)) (u : α) (j : α → α)
    (inside : j ∈ xs) (fixed : j u = u)
    (comm : ∀ a ∈ xs, ∀ x, j (a x) = a (j x)) :
    distribute f zero xs u = f u := by
  induction xs generalizing u with
  | nil => simp at inside
  | cons a xs ih =>
    rw [distribute]
    rcases List.mem_cons.mp inside with eq | tail
    · subst a
      rw [fixed, cancel]
    · have c : ∀ b ∈ xs, ∀ x, j (b x) = b (j x) := fun b hb =>
        comm b (List.mem_cons.mpr (Or.inr hb))
      have e : j (a u) = a u := by
        rw [comm a (List.mem_cons.mpr (Or.inl rfl)) u, fixed]
      rw [ih u tail fixed c, ih (a u) tail e c, recover]

#print axioms present
end Signed

section Tail
variable {α β : Type}

/-- An observation insensitive to one more adjacent exchange is
    independent of the chosen permutation of the remaining atoms. -/
theorem tailIndependent (f : List α → β)
    (swap : ∀ pre a b post, f (pre ++ a :: b :: post) = f (pre ++ b :: a :: post))
    {u v : List α} (h : u.Perm v) (pre : List α) :
    f (pre ++ u) = f (pre ++ v) := by
  induction h generalizing pre with
  | nil => rfl
  | cons x _ ih => simpa [List.append_assoc] using ih (pre ++ [x])
  | swap a b l => exact swap _ _ _ _
  | trans _ _ ih1 ih2 => exact (ih1 pre).trans (ih2 pre)

#print axioms tailIndependent
end Tail
end Logic.CantorOrder
