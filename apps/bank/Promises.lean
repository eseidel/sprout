import apps.bank.Implicit

/-! # Bank: the explicit spec

What the user asked for, as promises, each with their words (`asked`). Append-only: only
the user retires one, by saying so, and a request that contradicts one stops and is
explained to them. `Implicit.lean` holds what the agents added. -/

namespace Promises.Bank
open Sprout

def buttonsAreRounded : Promise where
  text := "Every button has rounded corners."
  name := "buttons_are_rounded"
  asked := "I really wish that the buttons had rounded corners."
  holds tr :=
    let screen := tr.now.screen
    (buttonBoxes screen).all fun (x, y, w, h, fill) =>
      [(x, y), (x + w - 1, y), (x, y + h - 1), (x + w - 1, y + h - 1)].all fun corner =>
        pixel screen corner != fill

def explicit : List Promise := [buttonsAreRounded]

def all : List Promise := explicit ++ implicit

end Promises.Bank
