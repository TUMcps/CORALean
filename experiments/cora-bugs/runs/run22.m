% run22: linearSys/post with 'wrapping-free' misses the flow. x' = x + 1 from {0}, timeStep = 1/8, taylorTerms = 2:
% the time-point sets of initReach and post against the state e^t - 1 over 60 steps, and the same run with 'standard'.
here = fileparts(fileparts(mfilename('fullpath'))); addpath(here);
for alg = {'wrapping-free', 'standard'}
    linsys = linearSys('s', 1, 1);
    params = struct('R0', zonotope(0), 'U', zonotope(0), 'uTrans', 1, 'tStart', 0);
    options = struct('timeStep', 0.125, 'taylorTerms', 2, 'zonotopeOrder', 50, 'linAlg', alg{1}, ...
        'reductionTechnique', 'girard', 'originContained', true, 'compTimePoint', true);
    for i = 1:options.taylorTerms+1
        options.factor(i) = options.timeStep^i/factorial(i);
    end
    [Rk, options] = initReach(linsys, params.R0, params, options);
    first = 0; at27 = '';
    for k = 1:60
        if k > 1
            [Rk, options] = post(linsys, Rk, params, options);
        end
        x = exp(k*options.timeStep) - 1; I = interval(Rk.tp);
        if first == 0 && (x > supremum(I) || x < infimum(I)), first = k; end
        if k == 27, at27 = sprintf('[%.6f, %.6f], state %.6f', infimum(I), supremum(I), x); end
    end
    fprintf('RES|linearSys post %s|step 27: %s; first step that misses the state: %d (0 = none)\n', ...
        alg{1}, at27, first);
end
