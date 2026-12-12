// Shared setup for the crate-level Rustdoc examples.

use phay_typing::types::{
    DefSource, TypeBasic, TypeConfig, TypeContext, TypeDefId, TypeVar, VarSource,
};
use std::fmt;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Basic {
    Integer,
    Number,
    Text,
}

impl fmt::Display for Basic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl TypeBasic for Basic {
    fn conjunction_is_empty(positive: &[&Self], negative: &[&Self]) -> bool {
        Self::containment_conjunction_is_empty(
            positive,
            negative,
            &[Self::Number, Self::Text],
            |a, b| a == b || matches!((a, b), (Self::Integer, Self::Number)),
        )
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Name(u64);

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl TypeVar for Name {
    fn is_free(&self) -> bool {
        true
    }
}

impl TypeDefId for Name {}

#[derive(Default)]
pub struct Names(u64);

impl Names {
    fn next(&mut self) -> Name {
        let name = Name(self.0);
        self.0 = self.0.checked_add(1).expect("ran out of names");
        name
    }
}

impl VarSource for Names {
    type Var = Name;

    fn fresh(&mut self) -> Name {
        self.next()
    }
}

impl DefSource for Names {
    type DefId = Name;

    fn fresh(&mut self) -> Name {
        self.next()
    }
}

pub struct Config;

impl TypeConfig for Config {
    type Basic = Basic;
    type Var = Name;
    type DefId = Name;
    type Label = &'static str;
    type Vars = Names;
    type Defs = Names;
}

pub fn context() -> TypeContext<Config> {
    TypeContext::new(Names::default(), Names::default())
}
