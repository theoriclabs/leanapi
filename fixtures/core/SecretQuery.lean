import LeanApi.Core

open LeanApi.Core LeanDb.Model Ontology

def byEmail (email : Option Email) : ReadOp Empty Unit := pure ()

def rejected : Api := [getQuery "/by-email" byEmail]
