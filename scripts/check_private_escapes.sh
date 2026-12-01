#!/usr/bin/env bash
# Capabilities are not forged outside the framework.
#
# `Auth α` (an authenticated actor) has a private constructor, so application
# code cannot write `⟨otherUser⟩ : Auth UserId`. Lean 4 has no friend modules,
# so the framework's other files reach it through the `LeanApi.Internal`
# namespace (`Internal.authOf`). This check refuses any mention of that
# namespace (or of any `LeanApi.….Internal` namespace) outside `LeanApi/` and
# `tests/`: examples and applications get actors only from authentication.
#
# An `open` line is refused when one of the namespaces it opens is `Internal`
# itself or ends in `.Internal`, unless it belongs to the toolchain (`Std.…`,
# `Lean.…`, `Init.…`): `open Std.Http.Internal` (the HTTP test transport) is not
# a framework escape, while `open LeanApi.Internal`, `open LeanApi.X.Internal`
# and a bare `open Internal` are.
#
#   ./scripts/check_private_escapes.sh    exit 1 on any use outside the framework
set -euo pipefail
cd "$(dirname "$0")/.."
outside() { grep -v -E '^\./(\.lake|LeanApi|tests)/' || true; }
# Mentions anywhere on a line: the forging helper, or a LeanApi internal namespace.
mentions=$(grep -rn --include='*.lean' -E '\bInternal\.authOf\b|\bLeanApi(\.[A-Za-z0-9_]+)*\.Internal\b' . | outside)
# `open` lines: inspect each opened namespace.
opens=$(grep -rn --include='*.lean' -E '^\s*open\s.*\bInternal\b' . | outside | perl -ne '
  my ($location, $code) = /^(\.\/[^:]+:\d+:)(.*)$/ or next;
  (my $names = $code) =~ s/^\s*open\s+//;
  $names =~ s/\([^)]*\)//g;          # `open Foo (bar baz)`: the selected names are not namespaces
  $names =~ s/\s+in\s*$//;           # `open … in`
  for my $name (split /\s+/, $names) {
    next unless $name =~ /(^|\.)Internal$/;
    next if $name =~ /^(Std|Lean|Init)\./;
    print "$location$code\n";
    last;
  }')
hits=$(printf '%s\n%s\n' "$mentions" "$opens" | sed '/^$/d' | sort -u)
if [ -n "$hits" ]; then
  echo "LeanApi.Internal used outside the framework (only authentication may make an Auth):"
  echo "$hits"
  exit 1
fi
echo "no framework internals used outside LeanApi/ and tests/"
