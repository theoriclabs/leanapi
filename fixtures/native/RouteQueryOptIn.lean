import TestsNative.QueryBinding

-- Plain GET remains path-only even when the remaining fields have query codecs.
def rejected := route_binding% get "/search/:mode" QueryBindingFixture.search.operation
